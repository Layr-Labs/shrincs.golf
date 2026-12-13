import ShrincsGolfCandidate.Match.Machine.SignChain
import ShrincsGolfCandidate.Match.Machine.FtsOwnerSpec
import ShrincsGolfCandidate.Match.Machine.Hash

/-! # `bgs_build_owner`, first part: tools, calls, chains, parents, leaves of rounds 0 to 13 (`FtsOwner1.lean`)

Port of `S2795/Machine/FtsOwner*.lean`. -/

namespace ShrincsGolfCandidate.S2769.Machine.FtsOwn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.SgVm

set_option maxRecDepth 8000

section Tools

/-! ### Values that only the ideal computation returns -/

theorem query_inj {α : Type} {q q' : Query} {g g' : BitVec 256 → OracleComp HashSpec α}
    (h : (hQuery q >>= g) = (hQuery q' >>= g')) : q = q' ∧ g = g' := by
  have h' : (PFunctor.FreeM.liftBind q g : OracleComp HashSpec α) = PFunctor.FreeM.liftBind q' g' := h
  cases h'; exact ⟨rfl, rfl⟩

theorem simQ_inv {β : Type} {R : Execution → β → Nat → Nat → Prop} {E : OracleComp HashSpec Execution} {q : Query}
    {g : BitVec 256 → OracleComp HashSpec β} (h : ExecSim R E (hQuery q >>= g)) :
    ∃ f, E = (hQuery q >>= f) ∧ ∀ a, ExecSim (fun e b blks calls => R e b (q.blocks + blks) (1 + calls)) (f a) (g a) := by
  generalize hI : (hQuery q >>= g) = I at h
  cases h with
  | pure _ =>
    have h' : (PFunctor.FreeM.liftBind q g : OracleComp HashSpec β) = PFunctor.FreeM.pure _ := hI
    cases h'
  | query_bind h =>
    obtain ⟨rfl, rfl⟩ := query_inj hI
    exact ⟨_, rfl, h⟩

/-- A run that fits every guess `y` of the value of `p` fits the true value. -/
theorem sim_ghost {X β : Type} [Inhabited X] (p : OracleComp HashSpec X) (G : X → X → OracleComp HashSpec β) :
    ∀ (R : Execution → β → Nat → Nat → Prop) (E : OracleComp HashSpec Execution),
      (∀ y, ExecSim R E (p >>= fun x => G x y)) → ExecSim R E (p >>= fun x => G x x) := by
  induction p using OracleComp.inductionOn with
  | pure a => intro R E h; exact h a
  | query_bind q k ih =>
    intro R E h
    obtain ⟨f, rfl, _⟩ := simQ_inv (g := fun u => k u >>= fun x => G x default) (h default)
    refine ExecSim.query_bind (g := fun u => k u >>= fun x => G x x) fun a => ih a _ _ fun y => ?_
    obtain ⟨f', hf, h'⟩ := simQ_inv (g := fun u => k u >>= fun x => G x y) (h y)
    obtain ⟨_, rfl⟩ := query_inj hf
    exact h' a

/-- The machine does not need the middle value of a computation that it runs in one go. -/
theorem run_ghost {X α : Type} [Inhabited X] {image : Image} {s : MachineState} {p : OracleComp HashSpec X} {g : X → OracleComp HashSpec α} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} (h : SimRun image s (p >>= g) m P) :
    SimRun image s (p >>= fun x => g x >>= fun a => pure (a, x)) m (fun t b c => P t b.1 c) := by
  classical
  obtain ⟨I, hI⟩ : ∃ I, I = (p >>= fun x => g x >>= fun a => pure (a, x)) := ⟨_, rfl⟩
  have ex : ∀ a, Out (p >>= g) a → ∃ x, Out I (a, x) := fun a ha => ha (fun a => ∃ x, Out I (a, x)) <|
    (Out.all p).bind fun x hx => (Out.all (g x)).mono fun a ha => ⟨x, hI ▸ hx.bind (ha.bind (Out.pure _))⟩
  obtain ⟨f, hf1, hf2⟩ : ∃ f : α → X → X, (∀ a y, Out (p >>= g) a → Out I (a, f a y)) ∧ ∀ a y, Out I (a, y) → f a y = y :=
    ⟨fun a y => if Out I (a, y) then y else if h : ∃ x, Out I (a, x) then h.choose else y, fun a y ha => by
      dsimp only; split_ifs with h1 h2
      · exact h1
      · exact h2.choose_spec
      · exact absurd (ex a ha) h2, fun a y h => if_pos h⟩
  intro fuel hfuel β cont R hcont
  rw [← hI] at hcont ⊢
  rw [← PathInv.congr (f := fun b => cont (b.1, f b.1 b.2)) ((Out.all I).mono fun b hb => by rw [hf2 b.1 b.2 hb]), hI]
  have := sim_ghost p (fun x y => g x >>= fun a => cont (a, f a y)) R (Riscv.execute image fuel s) fun y => by
    have := h fuel hfuel (fun a => cont (a, f a y)) R fun t a c hp hc => hcont t (a, f a y) c ⟨hp.1, hf1 a y hp.2⟩ hc
    simpa only [bind_assoc] using this
  simpa only [bind_assoc, pure_bind] using this

/-! ### Runs -/

/-- `SimRun` in sign with one number `K` for the steps and for the cycles besides the hash calls, and at most `B` compressions. -/
def Run (s : MachineState) {α : Type} (p : OracleComp HashSpec α) (K B : Nat) (P : MachineState → α → Prop) : Prop :=
  SimRun emuSignImage s p K (fun t a c => P t a ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K ∧ c.blocks ≤ B)

variable {α β : Type} {s t : MachineState} {K K' B B' : Nat}

theorem Run.mono {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} (h : Run s p K B P) (hK : K ≤ K') (hB : B ≤ B') (hP : ∀ t a, P t a → Q t a) :
    Run s p K' B' Q := SimRun.conseq h hK fun t a c hc _ => ⟨hP t a hc.1, by omega, by omega⟩

theorem Run.ret {a : α} {P : MachineState → α → Prop} (h : P s a) : Run s (pure a) 0 0 P :=
  (SimRun.of_steps_val a (Steps.refl s)).conseq le_rfl fun t b c hc _ => by
    obtain ⟨rfl, rfl, rfl⟩ := hc; exact ⟨h, Nat.zero_le _, le_rfl⟩

theorem Run.steps {p : OracleComp HashSpec α} {P : MachineState → α → Prop} {k c : Nat} (hs : Steps emuSignImage s k c t) (hk : k ≤ c) (h : Run t p K B P) :
    Run s p (c + K) B P :=
  (SimRun.steps_then hs h).conseq (by omega) fun u a c' hc _ => by
    obtain ⟨c1, ⟨h1, h2, h3⟩, _, rfl⟩ := hc
    exact ⟨h1, by simp only [ExecCost.add, Nat.zero_add]; omega, by simp only [ExecCost.add, Nat.zero_add]; omega⟩

theorem Run.bind {p : OracleComp HashSpec α} {f : α → OracleComp HashSpec β} {P : MachineState → α → Prop} {Q : MachineState → β → Prop}
    (h : Run s p K B P) (h' : ∀ t a, P t a → Run t (f a) K' B' Q) : Run s (p >>= f) (K + K') (B + B') Q :=
  (SimRun.bind h (P₂ := fun _ _ _ t a c => Q t a ∧ c.cycles ≤ ORACLE_QUERY_RISCV_CYCLES * c.blocks + K' ∧ c.blocks ≤ B')
    fun t a _ hc _ => h' t a hc.1).conseq le_rfl fun u b c hc _ => by
    obtain ⟨_, _, c1, c2, ⟨_, h2, h3⟩, _, ⟨h4, h5, h6⟩, _, rfl⟩ := hc
    exact ⟨h4, by simp only [ExecCost.add, Nat.mul_add]; omega, by simp only [ExecCost.add]; omega⟩

/-- Ordinary steps after a run. -/
theorem Run.andThen {p : OracleComp HashSpec α} {P Q : MachineState → α → Prop} {c : Nat} (h : Run s p K B P)
    (h' : ∀ t a, P t a → ∃ u k, k ≤ c ∧ Steps emuSignImage t k c u ∧ Q u a) : Run s p (K + c) B Q := by
  have h2 : Run s (p >>= pure) (K + c) (B + 0) Q := Run.bind h fun t a ha => by
    obtain ⟨u, k, hk, hs, hq⟩ := h' t a ha
    exact Run.steps hs hk (Run.ret hq)
  rwa [bind_pure] at h2

/-- A loop: `Inv i as` holds at its head (after the last round: behind it). -/
theorem Run.seq {f : Nat → OracleComp HashSpec α} {n : Nat} (Inv : Nat → List α → MachineState → Prop)
    (h : ∀ i as u, i < n → as.length = i → Inv i as u → Run u (f i) K B fun t a => Inv (i + 1) (as ++ [a]) t) (h0 : Inv 0 [] s) :
    Run s (seqM f n 0) (n * K) (n * B) fun t as => as.length = n ∧ Inv n as t := by
  have key : ∀ m i as u, i + m = n → as.length = i → Inv i as u →
      Run u (seqM f m i) (m * K) (m * B) fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t := by
    intro m
    induction m with
    | zero => intro i as u hi hl hI; obtain rfl : i = n := by omega
              simp only [Nat.zero_mul]; exact Run.ret (by simpa using ⟨hl, hI⟩)
    | succ m ih =>
      intro i as u hi hl hI
      have h1 := Run.bind (h i as u (by omega) hl hI) (f := fun a => seqM f m (i + 1) >>= fun bs => pure (a :: bs)) (K' := m * K) (B' := m * B)
        (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t a ha => by
          have h2 := Run.bind (ih (i + 1) (as ++ [a]) t (by omega) (by simp [hl]) ha) (f := fun bs => pure (a :: bs)) (K' := 0) (B' := 0)
            (Q := fun t bs => (as ++ bs).length = n ∧ Inv n (as ++ bs) t) fun t bs hb => Run.ret (by simpa using hb)
          simpa only [Nat.add_zero] using h2
      exact h1.mono (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega) fun _ _ h => h
  simpa using key n 0 [] s (by omega) rfl h0

/-! ### Addresses as numbers -/

theorem shl_nat (a k : Nat) : BitVec.ofNat 64 a <<< k = BitVec.ofNat 64 (a * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

theorem shr_nat {a : Nat} (k : Nat) (h : a < 2 ^ 64) : BitVec.ofNat 64 a >>> k = BitVec.ofNat 64 (a / 2 ^ k) := by
  have : a / 2 ^ k ≤ a := Nat.div_le_self _ _
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt h, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h => by have := congrArg BitVec.toNat h; rwa [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this, fun h => by rw [h]⟩

theorem ult_nat {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [BitVec.ult, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb]

theorem av8 {a : Nat} (h8 : a % 8 = 0) (h : a + 8 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 8 = true :=
  accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)

theorem av1 {a : Nat} (h : a + 1 ≤ 0x1000000) : accessValid (BitVec.ofNat 64 a) 1 = true :=
  accessValid_of_nat _ 1 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h) (Nat.mod_one _)

/-- The frame of a run, at an address given as a number. -/
theorem mem_nat {rs : List (Nat × Nat)} (h : MemEqOutside rs s t) {a : Nat} (ha : a < 2 ^ 64) (hr : ∀ r ∈ rs, a < r.1 ∨ r.2 ≤ a) :
    t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := h _ (by rwa [bv_ofNat_toNat_of_lt ha])

/-- A node at an address given as a number. -/
def Nd (s : MachineState) (a : Nat) (nd : Node) : Prop :=
  s.getMem (BitVec.ofNat 64 a) = nodeLo0 nd ∧ s.getMem (BitVec.ofNat 64 (a + 8)) = nodeLo1 nd ∧
    s.getMem (BitVec.ofNat 64 (a + 16)) = BitVec.ofNat 64 (nodeHiBit nd)

theorem nd_iff {a : Nat} {nd : Node} : NodeAt s (BitVec.ofNat 64 a) nd ↔ Nd s a nd := by simp only [NodeAt, Nd, bv_ofNat_add]

theorem Nd.frame {rs : List (Nat × Nat)} {a : Nat} {nd : Node} (h : Nd s a nd) (hm : MemEqOutside rs s t) (ha : a + 24 ≤ 2 ^ 64)
    (hr : ∀ r ∈ rs, a + 24 ≤ r.1 ∨ r.2 ≤ a) : Nd t a nd :=
  ⟨(mem_nat hm (by omega) fun r h => by have := hr r h; omega).trans h.1, (mem_nat hm (by omega) fun r h => by have := hr r h; omega).trans h.2.1,
    (mem_nat hm (by omega) fun r h => by have := hr r h; omega).trans h.2.2⟩

/-- Three stores write a node. -/
theorem store3 {k0 k1 k2 : Addr} {v0 v1 v2 : E} {a : Nat} {nd : Node} (ht : ∀ x, t.getMem x = memEval s [(k2, v2), (k1, v1), (k0, v0)] x)
    (ha : a + 24 ≤ 2 ^ 64) (h0 : k0.eval s = BitVec.ofNat 64 a) (h1 : k1.eval s = BitVec.ofNat 64 (a + 8)) (h2 : k2.eval s = BitVec.ofNat 64 (a + 16))
    (e0 : v0.eval s = nodeLo0 nd) (e1 : v1.eval s = nodeLo1 nd) (e2 : v2.eval s = BitVec.ofNat 64 (nodeHiBit nd)) :
    Nd t a nd ∧ MemEqOutside [(a, a + 24)] s t := by
  refine ⟨⟨?_, ?_, ?_⟩, fun x hx => ?_⟩
  · rw [ht]; simp only [memEval, h0, h1, h2, e0]
    rw [if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_true]
  · rw [ht]; simp only [memEval, h0, h1, h2, e1]
    rw [if_neg (by rw [ofNat_inj (by omega) (by omega)]; omega), if_true]
  · rw [ht]; simp only [memEval, h0, h1, h2, e2, if_true]
  · have hx := hx _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, k < 24 → x ≠ BitVec.ofNat 64 (a + k) := by
      rintro k hk rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega
    rw [ht]; simp only [memEval, h0, h1, h2]
    rw [if_neg (hn 16 (by omega)), if_neg (hn 8 (by omega)), if_neg (by simpa using hn 0 (by omega))]

/-! ### Frames -/

/-- `t` differs from `s` only in registers `cl` and memory `rs`. -/
def Fr (cl : List Reg) (rs : List (Nat × Nat)) (s t : MachineState) : Prop := RegsPreserved cl s t ∧ MemEqOutside rs s t

theorem Fr.refl (cl : List Reg) (rs : List (Nat × Nat)) (s : MachineState) : Fr cl rs s s := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Every range of `rs` lies inside one of `rs'`. -/
def Sub (rs rs' : List (Nat × Nat)) : Prop := ∀ r ∈ rs, ∃ r' ∈ rs', r'.1 ≤ r.1 ∧ r.2 ≤ r'.2

theorem Sub.refl (rs : List (Nat × Nat)) : Sub rs rs := fun r h => ⟨r, h, le_rfl, le_rfl⟩

theorem Fr.weaken {cl cl' : List Reg} {rs rs' : List (Nat × Nat)} (h : Fr cl rs s t) (hc : ∀ r ∈ cl, r ∈ cl') (hr : Sub rs rs') : Fr cl' rs' s t :=
  ⟨h.1.mono hc, h.2.mono fun a ha r hr' => by obtain ⟨r', h1, h2, h3⟩ := hr r hr'; have := ha r' h1; omega⟩

theorem Fr.trans {u : MachineState} {cl : List Reg} {rs : List (Nat × Nat)} (h : Fr cl rs s t) (h' : Fr cl rs t u) : Fr cl rs s u :=
  ⟨h.1.trans h'.1 (fun _ h => h) fun _ h => h, h.2.trans h'.2⟩

end Tools

variable {s t : MachineState}

/-! ### Code blocks -/

/-- Address of instruction `i`. -/
abbrev pcO (i : Nat) : BitVec 64 := 0x2a58#64 + BitVec.ofNat 64 (4 * i)

macro "bbo_block " n:ident i:num k:num : command =>
  `(shrincs_block $n := symRun { noAlias := true } ((NAT_CODE_bbo.drop $i).take $k) (pcO $i) 40)

theorem blk {cfg : Config} {f i k : Nat} {r : Result} (hr : symRun cfg ((NAT_CODE_bbo.drop i).take k) (pcO i) f = some r) (hk : i + k ≤ 180)
    (hpc : s.pc = pcO i) (ho : r.obligs s) : Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (CodeAt.sub codeAt_NAT_bbo i k hk) s hpc ho

/-- Owner helpers packed between the jumps in the search routine. -/
macro "searchHelper " n:ident i:num k:num : command =>
  `(shrincs_block $n := symRun { noAlias := true } ((NAT_CODE_ms_search.drop $i).take $k) (NAT_PC_ms_search + BitVec.ofNat 64 (4 * $i)) 40)

theorem searchStep {cfg : Config} {f i k : Nat} {r : Result}
    (hr : symRun cfg ((NAT_CODE_ms_search.drop i).take k) (NAT_PC_ms_search + BitVec.ofNat 64 (4 * i)) f = some r)
    (hk : i + k ≤ 361) (hpc : s.pc = NAT_PC_ms_search + BitVec.ofNat 64 (4 * i)) (ho : r.obligs s) :
    Steps emuSignImage s r.steps r.cycles (r.toState s) :=
  symRun_sound hr (CodeAt.sub codeAt_NAT_ms_search i k hk) s hpc ho

theorem frR {r : Result} {cl : List Reg} (h : regFilePreserved cl r.st.regs = true) (hm : r.st.mem = []) (rs : List (Nat × Nat)) : Fr cl rs s (r.toState s) :=
  ⟨SymState.regsPreserved h s _, fun a _ => SymState.memEq_of_nil hm s _ a⟩

open Lean.Parser.Tactic in
/-- Evaluate the registers, checks and jumps of a block; addresses become sums of numbers. -/
macro "ev " "[" xs:simpLemma,* "]" : tactic =>
  `(tactic| simp only [Result.toState_getReg, Result.toState_pc, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, CmpOp.eval, RegFile.get,
    BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, $xs,*])

theorem Nd.w0 {a b : Nat} {nd : Node} (h : Nd s a nd) (e : b = a) : s.getMem (BitVec.ofNat 64 b) = nodeLo0 nd := e ▸ h.1
theorem Nd.w1 {a b : Nat} {nd : Node} (h : Nd s a nd) (e : b = a + 8) : s.getMem (BitVec.ofNat 64 b) = nodeLo1 nd := e ▸ h.2.1
theorem Nd.w2 {a b : Nat} {nd : Node} (h : Nd s a nd) (e : b = a + 16) : s.getMem (BitVec.ofNat 64 b) = BitVec.ofNat 64 (nodeHiBit nd) := e ▸ h.2.2

/-- `n` nodes, 32 bytes apart. -/
def Arr (s : MachineState) (A n : Nat) (g : Nat → Node) : Prop := ∀ j < n, Nd s (A + 32 * j) (g j)

theorem getD_push {α : Type} (as : List α) (a d : α) (j : Nat) : (as ++ [a]).getD j d = if j < as.length then as.getD j d else if j = as.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · simp [h2]
  · rw [List.getElem?_eq_none (by simp; omega)]; rfl

/-- The array grows by one node. -/
theorem Arr.push {α : Type} {A i : Nat} {as : List α} {a d : α} {f : α → Node} {rs : List (Nat × Nat)} (h : Arr s A i fun j => f (as.getD j d)) (hl : as.length = i)
    (hA : A + 32 * i + 24 ≤ 2 ^ 64) (hn : Nd t (A + 32 * i) (f a)) (hm : MemEqOutside rs s t) (hr : ∀ r ∈ rs, A + 32 * i ≤ r.1 ∨ r.2 ≤ A) :
    Arr t A (i + 1) fun j => f ((as ++ [a]).getD j d) := by
  intro j hj
  simp only [getD_push]
  rcases (show j < i ∨ j = i by omega) with hji | rfl
  · rw [if_pos (by omega)]
    exact (h j hji).frame hm (by omega) fun r h' => by have := hr r h'; omega
  · rw [if_neg (by omega), if_pos hl.symm]; exact hn

theorem Arr.frame {A n : Nat} {g : Nat → Node} {rs : List (Nat × Nat)} (h : Arr s A n g) (hm : MemEqOutside rs s t) (hA : A + 32 * n ≤ 2 ^ 64)
    (hr : ∀ r ∈ rs, A + 32 * n ≤ r.1 ∨ r.2 ≤ A) : Arr t A n g :=
  fun j hj => (h j hj).frame hm (by omega) fun r h' => by have := hr r h'; omega

/-! ### Calls -/

abbrev hbR : Nat × Nat := (0x1000, 0x1060)

theorem chainCall (hpc : s.pc = NAT_PC_run_chain) {R : BitVec 64} (hR : s.getReg .x1 &&& ~~~1#64 = R) (pos r ow d j st n : Nat) (nd : Node)
    (hb : st + n < 128) (h : NodeRegs s .x10 .x11 .x12 nd) (h13 : s.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r j d 0 0)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow)) (h15 : s.getReg .x15 = BitVec.ofNat 64 st) (h16 : s.getReg .x16 = BitVec.ofNat 64 n)
    (h17 : s.getReg .x17 = if r = 14 ∧ d = 2 then 1#64 else 0#64) :
    Run s (ftsChainM pos r ow d j st n nd) (28 + 23 * n) n fun t x => t.pc = R ∧ NodeRegs t .x10 .x11 .x12 x ∧ Fr callerClob [hbR] s t := by
  rw [← chainIdeal_eq_ftsChainM]
  refine (SharedSign.runChain_spec codeAt_NAT_run_chain codeAt_NAT_worker s hpc KIND_BGS_GUARD r j d (bgsWord1 pos 0 ow) st n _ nd hb h.1 h.2.1 h.2.2 h13 h14 h15 h16
    (fun _ => by rw [h17]; simp)).conseq (by omega) ?_
  rintro t x c ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _⟩ _
  exact ⟨⟨h1.trans hR, ⟨h2, h3, h4⟩, h5.mono (by decide), h6⟩, by rw [h9]; nlinarith, h9.le⟩

private theorem chainResume (hpc : s.pc = NAT_PC_run_chain) {R : BitVec 64} (hR : s.getReg .x1 &&& ~~~1#64 = R) (pos r ow d j st n : Nat) (nd : Node)
    (hb : st + n < 128) (h : NodeRegs s .x10 .x11 .x12 nd) (h13 : s.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r j d st 0)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 (bgsWord1 pos 0 ow)) (h15 : s.getReg .x15 = 0#64) (h16 : s.getReg .x16 = BitVec.ofNat 64 n)
    (h17 : s.getReg .x17 = 0#64) (hord : ¬(r = 14 ∧ d = 2)) :
    Run s (ftsChainM pos r ow d j st n nd) (28 + 23 * n) n fun t x => t.pc = R ∧ NodeRegs t .x10 .x11 .x12 x ∧ (st = 0 → t.getReg .x13 = packHdr0 0 KIND_BGS_GUARD r j d n 0) ∧ t.getReg .x15 = 0#64 ∧ Fr callerClob [hbR] s t := by
  rw [← chainIdeal_eq_ftsChainM, show decide (r = 14 ∧ d = 2) = false by simp [hord]]
  refine (SharedSign.runChainHeader codeAt_NAT_run_chain codeAt_NAT_worker s hpc KIND_BGS_GUARD r j d (bgsWord1 pos 0 ow) st n false nd
    0 (by decide) (by simp) hb h.1 h.2.1 h.2.2 (by rw [h13, h15]; simp) (by intro e; subst st; exact h13) h14 h15 h16 (fun _ => h17)).toSimRun.conseq (by omega) ?_
  rintro t x c ⟨h1, h2, h3, h4, ha, h5, h6, h7, h8, h9, _⟩ _
  exact ⟨⟨h1.trans hR, ⟨h2, h3, h4⟩, ha, (h5 .x15 (by decide)).trans h15, h5.mono (by decide), h6⟩, by rw [h9]; nlinarith, h9.le⟩

theorem mergeCall (hpc : s.pc = NAT_PC_hash_merge_m) {R : BitVec 64} (hR : s.getReg .x1 &&& ~~~1#64 = R) (kind r w j d : Nat) (a b : Node)
    (h10 : s.getReg .x10 = packHdr0 0 kind r j d 0 0) (h11 : s.getReg .x11 = BitVec.ofNat 64 w)
    (ha : NodeRegs s .x12 .x13 .x14 a) (hb : NodeRegs s .x15 .x16 .x17 b) :
    Run s (hQuery (wireCircuit 1 le_rfl kind r w j d 0 [a, b])) 20 1 fun t x => t.pc = R ∧ HoutAt t x ∧ t.getReg .x12 = ADDR_HOUT ∧ Fr callerClob [hbR] s t := by
  refine (hashMergePacket codeAt_NAT_hash_merge_m s hpc kind r w j d 0 a b h10 h11 ha.1 ha.2.1 ha.2.2 hb.1 hb.2.1 hb.2.2).conseq le_rfl ?_
  rintro t x c ⟨h1, h2, h3, h4, h5, h6, h7, _, _, _, xp, _, rfl⟩ _
  refine ⟨⟨h1.trans hR, fun i hi => ?_, xp, h6.mono (by decide), h7⟩, by simp only; omega, le_rfl⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  exacts [h2, h3, h4, h5]

theorem c1Call (hpc : s.pc = NAT_PC_hout_node_c1) {R : BitVec 64} (hR : s.getReg .x1 &&& ~~~1#64 = R) {x : BitVec 256} (h7 : s.getReg .x7 = 7#64) (hp : s.getReg .x12 = ADDR_HOUT)
    (h : HoutAt s x) : ∃ t, Steps emuSignImage s 12 15 t ∧ t.pc = R ∧ NodeRegs t .x10 .x11 .x12 (chainNodeOf x) ∧ Fr callerClob [] s t := by
  obtain ⟨t, h0, h1, h2, h3, h4, h5, h6⟩ := SignOut.houtCore_chain_spec codeAt_NAT_hout_nodem s hpc hp h7 x (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide))
  exact ⟨t, h0, h1.trans hR, ⟨h2, h3, h4⟩, h5.mono (by decide), fun a _ => h6 a⟩

/-! ### Header words -/

theorem hdr {k r j d : Nat} (hk : k < 16) (hr : r < 16) (hj : j < 4096) (hd : d < 32) :
    ((BitVec.ofNat 64 (k * 256) ||| BitVec.ofNat 64 r <<< 12) ||| BitVec.ofNat 64 j <<< 16) ||| BitVec.ofNat 64 d <<< 28 = packHdr0 0 k r j d 0 0 := by
  have h := packHdr0_or_fields 0 k r j d 0 (by decide) hk hr hj hd (by decide)
  rw [shl_nat k 8] at h
  simpa using h

theorem hdr0 {k r j : Nat} (hk : k < 16) (hr : r < 16) (hj : j < 4096) :
    (BitVec.ofNat 64 (k * 256) ||| BitVec.ofNat 64 r <<< 12) ||| BitVec.ofNat 64 j <<< 16 = packHdr0 0 k r j 0 0 0 := by
  simpa using hdr hk hr hj (show 0 < 32 by decide)

/-! ### Chains in two parts -/

theorem chain_add (pos r ow d j : Nat) : ∀ a st b nd, ftsChainM pos r ow d j st (a + b) nd =
    ftsChainM pos r ow d j st a nd >>= ftsChainM pos r ow d j (st + a) b
  | 0, st, b, nd => by simp [ftsChainM]
  | a + 1, st, b, nd => by
    rw [show a + 1 + b = a + b + 1 by omega]
    simp only [ftsChainM, bind_assoc]
    refine bind_congr fun x => ?_
    rw [chain_add pos r ow d j a (st + 1) b, show st + 1 + a = st + (a + 1) by omega]

/-- A chain that runs in one go. -/
theorem chain_full {pos r ow d j e : Nat} {nd : Node} {K B : Nat} {P : MachineState → Node → Prop} (he : e ≤ cap r d)
    (h : Run s (ftsChainM pos r ow d j 0 (cap r d) nd) K B P) : Run s (ftsChainSaveM pos r ow d j e nd) K B fun t b => P t b.1 := by
  have e1 := chain_add pos r ow d j (cap r d - e) 0 e nd
  rw [Nat.sub_add_cancel he, Nat.zero_add] at e1
  rw [e1] at h
  exact run_ghost h

/-! ### What stays fixed -/

/-- One call: round, owner, position, free stack bytes, output address, opened leaf and digits, and whether the owner is the opened one. -/
structure Own where
  (r ow pos F dst lf : Nat) (act : Bool) (ds : List Nat)

structure Own.Ok (o : Own) : Prop where
  r : o.r < 15
  F8 : o.F % 8 = 0
  F0 : 0x200000 ≤ o.F
  F1 : o.F + 144 ≤ 0xfffa70
  d8 : o.dst % 8 = 0
  d0 : 0xa0000 ≤ o.dst
  d1 : o.dst + 64 ≤ 0xb0000
  lf : o.lf < 2 ^ roundL o.r
  ds : ∀ d, o.ds.getD d 0 ≤ cap o.r d

/-- Row of the round table. -/
def rowW (r : Nat) : BitVec 64 := roWords.getD (89 + r) 0

theorem row_facts : ∀ r < 15, (∀ d < roundL r, (extractByte (rowW r) d).zeroExtend 64 = BitVec.ofNat 64 (cap r d)) ∧
    (r ≠ 14 → (extractByte (rowW r) 4).zeroExtend 64 = BitVec.ofNat 64 (roundL r)) ∧
    (extractByte (rowW r) 7).zeroExtend 64 = BitVec.ofNat 64 (1 + ftsEdgeOff r) := by decide +kernel

theorem shape : ∀ r < 15, roundL r ≤ 4 ∧ 2 ≤ roundL r ∧ (r = 14 → roundL r = 2) ∧ 1 + ftsEdgeOff r + roundL r ≤ 47 ∧ ∀ d < 4, cap r d ≤ 14 ∨ r = 14 ∧ d = 2 := by
  decide +kernel

structure Ctx (o : Own) (s : MachineState) : Prop where
  x2 : s.getReg .x2 = BitVec.ofNat 64 o.F
  x8 : s.getReg .x8 = BitVec.ofNat 64 o.r
  x19 : s.getReg .x19 = if o.act then BitVec.ofNat 64 o.lf else -1
  x20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow)
  x21 : s.getReg .x21 = BitVec.ofNat 64 (roundL o.r)
  out : s.getMem (BitVec.ofNat 64 (o.F + 104)) = BitVec.ofNat 64 o.dst
  rowP : s.getMem (BitVec.ofNat 64 (o.F + 112)) = BitVec.ofNat 64 (0xfffd38 + 8 * o.r)
  row : s.getMem (BitVec.ofNat 64 (0xfffd38 + 8 * o.r)) = rowW o.r
  dig : ∀ d < (caps o.r).length, s.getMem (BitVec.ofNat 64 (0x1240 + 8 * d)) = BitVec.ofNat 64 (o.ds.getD d 0)

/-- Registers that the climb changes. -/
def cClob : List Reg := callerClob ++ [.x22, .x23, .x24, .x25, .x26, .x27]
/-- Everything that the climb may write. -/
def cWr (o : Own) : List (Nat × Nat) := [(0x1000, 0x1060), (0x2000, 0x2600), (0x4500, 0x4540), (0x5c200, 0x5c600), (0xa0000, 0xb0000), (o.F + 120, o.F + 144)]

theorem Ctx.frame {o : Own} (ok : o.Ok) (h : Ctx o s) {cl : List Reg} {rs : List (Nat × Nat)} (hf : Fr cl rs s t) (hc : ∀ r ∈ cl, r ∈ cClob) (hr : Sub rs (cWr o)) : Ctx o t := by
  have hf := hf.weaken hc hr
  have h1 := ok.r; have h2 := ok.F0; have h3 := ok.F1
  have hc4 : (caps o.r).length ≤ 4 := by unfold caps; split_ifs <;> decide
  have key : ∀ a, a + 8 ≤ 0x1000000 → (0x1060 ≤ a ∧ a < 0x2000 ∨ 0x200000 ≤ a ∧ (a < o.F + 120 ∨ o.F + 144 ≤ a)) →
      t.getMem (BitVec.ofNat 64 a) = s.getMem (BitVec.ofNat 64 a) := fun a ha h => mem_nat hf.2 (by omega) fun r hr => by
    simp only [cWr, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
  exact ⟨(hf.1 _ (by decide)).trans h.x2, (hf.1 _ (by decide)).trans h.x8, (hf.1 _ (by decide)).trans h.x19, (hf.1 _ (by decide)).trans h.x20,
    (hf.1 _ (by decide)).trans h.x21, (key _ (by omega) (by omega)).trans h.out, (key _ (by omega) (by omega)).trans h.rowP,
    (key _ (by omega) (by omega)).trans h.row, fun d hd => (key _ (by omega) (by omega)).trans (h.dig d hd)⟩

/-- Node whose chain is opened at level `d`. -/
def Own.sib (o : Own) (d : Nat) : Nat := o.lf / 2 ^ (roundL o.r - 1 - d) ^^^ 1
def Own.slot (o : Own) (d : Nat) : Nat := slotA (1 + ftsEdgeOff o.r + d)

theorem Own.Ok.slot_le {o : Own} (ok : o.Ok) {d : Nat} (hd : d < roundL o.r) : o.slot d % 8 = 0 ∧ 0x2000 ≤ o.slot d ∧ o.slot d + 32 ≤ 0x2600 := by
  have := (shape o.r ok.r).2.2.2.1
  unfold Own.slot slotA; omega

theorem Own.Ok.sib_lt {o : Own} (ok : o.Ok) {d : Nat} (hd : d < roundL o.r) : o.sib d < 2 ^ (d + 1) := by
  refine Nat.xor_lt_two_pow ?_ (Nat.one_lt_two_pow (by omega))
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show d + 1 + (roundL o.r - 1 - d) = roundL o.r by omega]
  exact ok.lf

theorem Own.Ok.cap_le {o : Own} (ok : o.Ok) {d : Nat} (hd : d < roundL o.r) : cap o.r d ≤ 14 ∧ ¬ (o.r = 14 ∧ d = 2) := by
  have h := shape o.r ok.r
  have h1 : ¬ (o.r = 14 ∧ d = 2) := by rintro ⟨h1, rfl⟩; have := h.2.2.1 h1; omega
  exact ⟨(h.2.2.2.2 d (by omega)).resolve_right h1, h1⟩

/-! ### One chain -/

bbo_block jA 101 15
bbo_block jB 116 7
bbo_block jGate 123 1
bbo_block jC 125 11
searchHelper jTail 317 3
bbo_block jE 135 1
searchHelper ownerLoad 331 7
bbo_block ownerStore 165 7
bbo_block jNext 140 1
bbo_block pGate 161 1
bbo_block pNext 162 1
bbo_block pHeader 149 8
bbo_block jOut 136 1
bbo_block jF 137 3

/-- Load node `j` and compare `j` with the opened sibling. -/
theorem jA_run {o : Own} (ok : o.Ok) {d j : Nat} {nd : Node} (hpc : s.pc = pcO 101) (c : Ctx o s) (hd : d < roundL o.r) (hj : j < 16)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (hn : Nd s (0x5c200 + 32 * j) nd) :
    ∃ t, Steps emuSignImage s 15 15 t ∧ t.pc = (if BitVec.ofNat 64 j = s.getReg .x26 then pcO 116 else pcO 135) ∧ NodeRegs t .x10 .x11 .x12 nd ∧
      t.getReg .x13 = packHdr0 0 KIND_BGS_GUARD o.r j d 0 0 ∧
      t.getReg .x15 = 0#64 ∧ t.getReg .x16 = s.getReg .x25 ∧ Fr callerClob [] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1
  refine ⟨jA.res.toState s, blk jA (by decide) hpc ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, rfl, rfl, frR rfl rfl _⟩
  · ev [jA.res, h27, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [jA.res, h27]
    by_cases h : BitVec.ofNat 64 j = s.getReg .x26 <;> simp [h] <;> rfl
  · ev [jA.res, h27, shl_nat, bv_ofNat_add]; exact hn.w0 (by omega)
  · ev [jA.res, h27, shl_nat, bv_ofNat_add]; exact hn.w1 (by omega)
  · ev [jA.res, h27, shl_nat, bv_ofNat_add]; exact hn.w2 (by omega)
  · have tagged : ∀ r < 16, BitVec.ofNat 64 r <<< 12 + 768#64 = BitVec.ofNat 64 (3*256) ||| BitVec.ofNat 64 r <<< 12 := by decide +kernel
    ev [jA.res, h27, h24, c.x8, tagged o.r (by omega)]; exact hdr (k := 3) (j := j) (by decide) (by omega) (by omega) (by omega)

/-- First part of the opened chain. -/
theorem jOff {s : MachineState} (hz : s.getReg .x22 ≠ 0#64) : (jTail.res.toState s).getReg .x17 = 0#64 := by
  have hn : (s.getReg .x22).ult (1#64) = false := by
    have hpos : (s.getReg .x22).toNat ≠ 0 := by
      intro eq; apply hz; exact BitVec.eq_of_toNat_eq eq
    simp [BitVec.ult]; omega
  ev [jTail.res,hn] <;> rfl

theorem jB_run {o : Own} (ok : o.Ok) {d : Nat} (hpc : s.pc = pcO 116) (c : Ctx o s) {flag : Word} (hz : (jTail.res.toState s).getReg .x17 = flag) (z15 : s.getReg .x15 = 0#64) (hd : d < (caps o.r).length) (hdn : d < 16) (hc : cap o.r d < 128)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h25 : s.getReg .x25 = BitVec.ofNat 64 (cap o.r d)) :
    ∃ t, Steps emuSignImage s 10 10 t ∧ t.pc = NAT_PC_run_chain ∧ t.getReg .x1 = pcO 123 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 (cap o.r d - o.ds.getD d 0) ∧ t.getReg .x17 = flag ∧
      t.getMem (BitVec.ofNat 64 (o.F + 128)) = BitVec.ofNat 64 (o.ds.getD d 0) ∧
      Fr [.x1, .x5, .x6, .x7, .x14, .x15, .x16, .x17] [(o.F + 120, o.F + 144)] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1; have h3 := ok.F0; have h4 := ok.F1; have h5 := ok.F8
  have hcl : roundL o.r ≤ (caps o.r).length := by unfold roundL caps; split_ifs <;> first | decide | omega
  have hD : s.getMem (BitVec.ofNat 64 (d * 8 + 4096 + 576)) = BitVec.ofNat 64 (o.ds.getD d 0) := by
    rw [← c.dig d (by omega)]; congr 2; omega
  have hsub : BitVec.ofNat 64 (cap o.r d) - BitVec.ofNat 64 (o.ds.getD d 0) = BitVec.ofNat 64 (cap o.r d - o.ds.getD d 0) := bv_ofNat_sub (ok.ds d) (by omega)
  have hm : ∀ x, (jB.res.toState s).getMem x = if x = BitVec.ofNat 64 (o.F + 128) then BitVec.ofNat 64 (o.ds.getD d 0) else s.getMem x := fun x => by
    rw [Result.toState_getMem]
    ev [jB.res, memEval, c.x2, h24, h25, shl_nat, bv_ofNat_add, hD, hsub]
  let u := jB.res.toState s
  have tail := searchStep jTail (by decide) (s := u) rfl trivial
  have fa : Fr [.x1, .x5, .x6, .x7, .x14, .x15, .x16, .x17] [(o.F + 120, o.F + 144)] s u := by
    refine ⟨SymState.regsPreserved rfl s _, fun x hx => ?_⟩
    have hx := hx _ (List.mem_singleton.mpr rfl)
    have hn : ∀ k, 120 ≤ k → k < 144 → x ≠ BitVec.ofNat 64 (o.F + k) := by
      rintro k hk hk' rfl; rw [bv_ofNat_toNat_of_lt (by omega)] at hx; simp only at hx; omega
    unfold u; rw [hm, if_neg (hn 128 (by omega) (by omega))]
  refine ⟨_, (blk jB (by decide) hpc ?_).trans tail, rfl, rfl, c.x20, z15, ?_, hz, ?_, (fa.trans (frR (r := jTail.res) rfl rfl _))⟩
  · ev [jB.res, c.x2, h24, shl_nat, bv_ofNat_add]
    exact ⟨av8 (by omega) (by omega), av8 (by omega) (by omega)⟩
  · change (jB.res.toState s).getReg .x16 = _; ev [jB.res, h24, h25, shl_nat, bv_ofNat_add, hD, hsub]
  · change (jB.res.toState s).getMem (BitVec.ofNat 64 (o.F + 128)) = _; rw [hm, if_pos rfl]

/-- Save the edge, then the second part. -/
theorem jC_run {o : Own} (ok : o.Ok) {d e : Nat} {hd0 : BitVec 64} {nd : Node} (hpc : s.pc = pcO 123) (c : Ctx o s) (hz : s.getReg .x22 ≠ 0#64) (hd : d < roundL o.r)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h : NodeRegs s .x10 .x11 .x12 nd) (m0 : s.getReg .x13 = hd0)
    (m1 : s.getMem (BitVec.ofNat 64 (o.F + 128)) = BitVec.ofNat 64 e) (m2 : s.getReg .x15 = 0#64) :
    ∃ t, Steps emuSignImage s 15 15 t ∧ t.pc = NAT_PC_run_chain ∧ t.getReg .x1 = pcO 136 ∧ t.getReg .x13 = hd0 ∧
      t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧ t.getReg .x15 = 0#64 ∧ t.getReg .x16 = BitVec.ofNat 64 e ∧ t.getReg .x17 = 0#64 ∧
      Nd t (o.slot d) nd ∧ Fr [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17] [(o.slot d, o.slot d + 24)] s t := by
  have gate := blk jGate (by decide) hpc trivial
  let y := jGate.res.toState s
  have py : y.pc = pcO 125 := by ev [y, jGate.res, bne_iff_ne]; rw [if_pos hz]; rfl
  have fy : Fr [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17] [(o.slot d, o.slot d + 24)] s y := frR rfl rfl _
  have h1 := ok.r; have h2 := (shape o.r ok.r).1; have h3 := ok.F0; have h4 := ok.F1; have h5 := ok.F8; have h6 := ok.slot_le hd
  have hb : UnOp.eval (.ld .bu 7) (rowW o.r) = BitVec.ofNat 64 (1 + ftsEdgeOff o.r) := (row_facts o.r ok.r).2.2
  have hS : (1 + ftsEdgeOff o.r + d) * 32 + 0x2000 = o.slot d := by unfold Own.slot slotA; omega
  have hm := store3 (s := y) (t := jC.res.toState y) (a := o.slot d) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [y,jGate.res,Result.toState_getMem,memEval,c.x2, c.rowP, c.row, hb, h24, shl_nat, bv_ofNat_add]; congr 1) (by ev [y,jGate.res,Result.toState_getMem,memEval,c.x2, c.rowP, c.row, hb, h24, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [y,jGate.res,Result.toState_getMem,memEval,c.x2, c.rowP, c.row, hb, h24, shl_nat, bv_ofNat_add]; congr 1; omega) h.1 h.2.1 h.2.2
  let u := jC.res.toState y
  have tail := searchStep jTail (by decide) (s := u) rfl trivial
  have fa : Fr [.x1, .x5, .x6, .x13, .x14, .x15, .x16, .x17] [(o.slot d, o.slot d + 24)] y u := ⟨SymState.regsPreserved rfl y _, hm.2⟩
  refine ⟨_, (gate.trans (blk jC (by decide) py ?_)).trans tail, rfl, rfl, ?_, c.x20, ?_, ?_, jOff (s := u) hz, hm.1, ((fy.trans fa).trans (frR (r := jTail.res) rfl rfl _))⟩
  · ev [jC.res, y, jGate.res, Result.toState_getMem,memEval,c.x2, c.rowP, c.row, hb, h24, shl_nat, bv_ofNat_add]
    repeat' apply And.intro
    all_goals first | exact av8 (by omega) (by omega) | (rw [Ne, ofNat_inj (by omega) (by omega)]; omega) | exact av1 (by omega) | omega
  · ev [jTail.res, u, jC.res, y, jGate.res, Result.toState_getMem,memEval,c.x2, bv_ofNat_add, m0]
  · ev [jTail.res, u, jC.res, y, jGate.res, Result.toState_getMem,memEval,c.x2, bv_ofNat_add, m2]
  · ev [jTail.res, u, jC.res, y, jGate.res, Result.toState_getMem,memEval,c.x2, bv_ofNat_add, m1]

/-- Whole chain. -/
theorem jE_run {o : Own} {cp : Nat} (hpc : s.pc = pcO 135) (c : Ctx o s) {flag : Word} (hz : (jTail.res.toState s).getReg .x17 = flag) (z15 : s.getReg .x15 = 0#64) (z16 : s.getReg .x16 = BitVec.ofNat 64 cp) :
    ∃ t, Steps emuSignImage s 4 4 t ∧ t.pc = NAT_PC_run_chain ∧ t.getReg .x1 = pcO 136 ∧ t.getReg .x14 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧
      t.getReg .x15 = BitVec.ofNat 64 0 ∧ t.getReg .x16 = BitVec.ofNat 64 cp ∧ t.getReg .x17 = flag ∧ Fr [.x1, .x14, .x15, .x16, .x17] [] s t := by
  let u := jE.res.toState s
  have tail := searchStep jTail (by decide) (s := u) rfl trivial
  exact ⟨_, (blk jE (by decide) hpc trivial).trans tail, rfl, rfl, c.x20, z15, z16, hz, ((frR (r := jE.res) rfl rfl _).trans (frR (r := jTail.res) rfl rfl _))⟩

/-- Store the end of chain `j` and close the loop. -/
theorem jF_run {j n : Nat} {nd : Node} (hpc : s.pc = pcO 136) (hj : j < 16) (hn : n ≤ 16) (hz : 0 < n) (h : NodeRegs s .x10 .x11 .x12 nd)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (h22 : s.getReg .x22 = BitVec.ofNat 64 n) :
    ∃ t, Steps emuSignImage s 12 12 t ∧ t.pc = (if j + 1 < n then pcO 101 else pcO 141) ∧ t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
      Nd t (0x5c400 + 32 * j) nd ∧ Fr (.x27 :: callerClob) [(0x5c400 + 32 * j, 0x5c400 + 32 * j + 24)] s t := by
  have gate := blk jOut (by decide) hpc trivial
  let y := jOut.res.toState s
  have nz : s.getReg .x22 ≠ 0#64 := by
    rw [h22]; exact fun e => hz.ne' ((ofNat_inj (a := n) (b := 0) (by omega) (by omega)).mp e)
  have py : y.pc = pcO 137 := by ev [y,jOut.res,beq_iff_eq,nz,if_false] <;> rfl
  have fy : Fr (.x27 :: callerClob) [(0x5c400+32*j,0x5c400+32*j+24)] s y := frR rfl rfl _
  have a := blk jF (by decide) py trivial
  let u := jF.res.toState y
  have b := blk ownerStore (by decide) (s := u) rfl (by
    ev [ownerStore.res, u, jF.res, y, jOut.res, h27, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega))
  let v := ownerStore.res.toState u
  have step := blk jNext (by decide) (s := v) (by ev [v,u,ownerStore.res,jF.res]; decide) trivial
  have hm := store3 (s := u) (t := v) (a := 0x5c400 + 32 * j) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [u, jF.res, y, jOut.res, h27, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [u, jF.res, y, jOut.res, h27, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [u, jF.res, y, jOut.res, h27, shl_nat, bv_ofNat_add]; congr 1; omega) h.1 h.2.1 h.2.2
  have fa : Fr (.x27 :: callerClob) [(0x5c400+32*j,0x5c400+32*j+24)] y u := frR rfl rfl _
  have fb : Fr (.x27 :: callerClob) [(0x5c400+32*j,0x5c400+32*j+24)] u v := ⟨SymState.regsPreserved rfl u _, hm.2⟩
  refine ⟨_, ((gate.trans a).trans b).trans step, ?_, ?_, hm.1, ((fy.trans fa).trans fb).trans (frR rfl rfl _)⟩
  · ev [jNext.res, v, ownerStore.res, u, jF.res, y, jOut.res, h27, h22, bv_ofNat_add, ult_nat (show j + 1 < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega), decide_eq_true_eq]
  · ev [jNext.res, v, ownerStore.res, u, jF.res, y, jOut.res, h27, bv_ofNat_add]

/-- What one chain may write besides its end. -/
def edR (o : Own) (d : Nat) : List (Nat × Nat) := [hbR, (o.F + 120, o.F + 144), if o.act then (o.slot d, o.slot d + 24) else hbR]

/-- Chain `j` of level `d`, up to the store of its end. -/
theorem chain_one {o : Own} (ok : o.Ok) {d j : Nat} {nd : Node} (hpc : s.pc = pcO 101) (c : Ctx o s) (hz : s.getReg .x22 ≠ 0#64) (hd : d < roundL o.r) (hj : j < 16)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h25 : s.getReg .x25 = BitVec.ofNat 64 (cap o.r d))
    (h26 : s.getReg .x26 = if o.act then BitVec.ofNat 64 (o.sib d) else -1) (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (hn : Nd s (0x5c200 + 32 * j) nd) :
    Run s (ftsChainSaveM o.pos o.r o.ow d j (o.ds.getD d 0) nd) (99 + 23 * cap o.r d) (cap o.r d) fun t b =>
      t.pc = pcO 136 ∧ NodeRegs t .x10 .x11 .x12 b.1 ∧ Fr callerClob (if o.act ∧ j = o.sib d then edR o d else [hbR]) s t ∧
        (o.act → j = o.sib d → Nd t (o.slot d) b.2) := by
  obtain ⟨t1, s1, p1, n1, a1, z15, z16, f1⟩ := jA_run ok hpc c hd hj h24 h27 hn
  have hcap := ok.cap_le hd
  have hsl := ok.sib_lt hd
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by have := (shape o.r ok.r).1; omega)
  have hiff : BitVec.ofNat 64 j = s.getReg .x26 ↔ o.act = true ∧ j = o.sib d := by
    rw [h26]
    cases o.act
    · simp only [Bool.false_eq_true, if_false, false_and, iff_false]
      rw [show (-1 : BitVec 64) = BitVec.ofNat 64 (2 ^ 64 - 1) from rfl, ofNat_inj (by omega) (by omega)]; omega
    · simp only [if_true, true_and]; exact ofNat_inj (by omega) (by omega)
  have c1 : Ctx o t1 := c.frame ok f1 (by decide) (by simp [Sub])
  have sbh : Sub [hbR] (cWr o) := by simp [Sub, cWr]
  by_cases hopen : o.act = true ∧ j = o.sib d
  · rw [if_pos (hiff.mpr hopen)] at p1
    have hsm := ok.slot_le hd; have hF0 := ok.F0; have hF1 := ok.F1
    have hcl : roundL o.r ≤ (caps o.r).length := by unfold roundL caps; split_ifs <;> first | decide | omega
    have hL := (shape o.r ok.r).1
    obtain ⟨t2, s2, p2, ra2, a2, b2, d2, e2, m1, f2⟩ := jB_run ok p1 c1 (jOff (by rw [f1.1 _ (by decide)]; exact hz)) z15 (d := d) (by omega) (by omega) (by omega) ((f1.1 _ (by decide)).trans h24) ((f1.1 _ (by decide)).trans h25)
    have f2' : Fr callerClob (edR o d) t1 t2 := f2.weaken (by decide) (by simp [Sub, edR])
    have c2 : Ctx o t2 := c1.frame ok f2 (by decide) (by simp [Sub, cWr])
    have n2 : NodeRegs t2 .x10 .x11 .x12 nd := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    rw [if_pos hopen]
    unfold ftsChainSaveM
    have hds := ok.ds d
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (Run.bind (chainResume p2 (R := pcO 123) (by rw [ra2]; decide) o.pos o.r o.ow d j 0 _ nd (by omega) n2
      ((f2.1 _ (by decide)).trans a1) a2 b2 d2 e2 hcap.2) (K' := 15 + (28 + 23 * o.ds.getD d 0 + 0)) (B' := o.ds.getD d 0 + 0) fun t3 mid h3 => ?_))).mono
      (by omega) (by omega) fun _ _ h => h
    obtain ⟨p3, n3, a3, z3, f3⟩ := h3
    have c3 : Ctx o t3 := c2.frame ok f3 (by decide) sbh
    have hk : ∀ k, 120 ≤ k → k < 144 → t3.getMem (BitVec.ofNat 64 (o.F + k)) = t2.getMem (BitVec.ofNat 64 (o.F + k)) := fun k _ _ => mem_nat f3.2 (by omega) (by
      simp only [List.mem_singleton, forall_eq]; omega)
    obtain ⟨t4, s4, p4, ra4, a4, b4, d4, e4, g4, N4, f4⟩ := jC_run ok p3 c3 (by rw [f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact hz) hd (by rw [f3.1 _ (by decide), f2.1 _ (by decide), f1.1 _ (by decide)]; exact h24) n3
      (a3 rfl) ((hk 128 (by omega) (by omega)).trans m1) z3
    have n4 : NodeRegs t4 .x10 .x11 .x12 mid := ⟨(f4.1 _ (by decide)).trans n3.1, (f4.1 _ (by decide)).trans n3.2.1, (f4.1 _ (by decide)).trans n3.2.2⟩
    refine Run.steps s4 le_rfl (Run.bind (chainResume p4 (R := pcO 136) (by rw [ra4]; decide) o.pos o.r o.ow d j (cap o.r d - o.ds.getD d 0) _ mid (by omega) n4 a4 b4 d4 e4
      g4 hcap.2) fun t5 fin h5 => ?_)
    obtain ⟨p5, n5, _, _, f5⟩ := h5
    have hb : Sub [hbR] (edR o d) := by simp [Sub, edR]
    have hid : ∀ r ∈ callerClob, r ∈ callerClob := fun _ h => h
    refine Run.ret ⟨p5, n5, ((((f1.weaken hid (by simp [Sub])).trans f2').trans (f3.weaken hid hb)).trans
      (f4.weaken (by decide) (by simp [Sub, edR, hopen.1]))).trans (f5.weaken hid hb), fun _ _ => ?_⟩
    exact N4.frame f5.2 (by omega) (by simp only [List.mem_singleton, forall_eq]; omega)
  · rw [if_neg (fun h => hopen (hiff.mp h))] at p1
    obtain ⟨t2, s2, p2, ra2, a2, b2, d2, e2, f2⟩ := jE_run p1 c1 (jOff (by rw [f1.1 _ (by decide)]; exact hz)) z15 (z16.trans h25)
    have n2 : NodeRegs t2 .x10 .x11 .x12 nd := ⟨(f2.1 _ (by decide)).trans n1.1, (f2.1 _ (by decide)).trans n1.2.1, (f2.1 _ (by decide)).trans n1.2.2⟩
    rw [if_neg hopen]
    refine (Run.steps s1 le_rfl (Run.steps s2 le_rfl (chain_full (ok.ds d) (chainCall p2 (R := pcO 136) (by rw [ra2]; decide) o.pos o.r o.ow d j 0 _ nd (by omega) n2
      ((f2.1 _ (by decide)).trans a1) a2 b2 d2 (by rw [if_neg hcap.2]; exact e2))))).mono (by omega) le_rfl ?_
    rintro t ⟨b, m⟩ ⟨h1, h2, h3⟩
    exact ⟨h1, h2, ((f1.weaken (fun _ h => h) (by simp [Sub])).trans (f2.weaken (by decide) (by simp [Sub]))).trans h3, fun h h' => absurd ⟨h, h'⟩ hopen⟩

abbrev endR : Nat × Nat := (0x5c400, 0x5c600)

/-! ### All chains of a level -/

theorem chains_run {o : Own} (ok : o.Ok) {d : Nat} {cur : List Node} (hpc : s.pc = pcO 101) (c : Ctx o s) (hd : d < roundL o.r)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ (d + 1))) (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h25 : s.getReg .x25 = BitVec.ofNat 64 (cap o.r d))
    (h26 : s.getReg .x26 = if o.act then BitVec.ofNat 64 (o.sib d) else -1) (h27 : s.getReg .x27 = BitVec.ofNat 64 0)
    (hcur : Arr s 0x5c200 (2 ^ (d + 1)) fun j => cur.getD j 0) :
    Run s (seqM (fun j => ftsChainSaveM o.pos o.r o.ow d j (o.ds.getD d 0) (cur.getD j 0)) (2 ^ (d + 1)) 0) (2 ^ (d + 1) * (111 + 23 * cap o.r d))
      (2 ^ (d + 1) * cap o.r d) fun t as => as.length = 2 ^ (d + 1) ∧ t.pc = pcO 141 ∧ Fr (.x27 :: callerClob) (endR :: edR o d) s t ∧
        (Arr t 0x5c400 (2 ^ (d + 1)) fun j => (as.getD j 0).1) ∧ (o.act → Nd t (o.slot d) (as.getD (o.sib d) 0).2) := by
  have hs16 : 2 ^ (d + 1) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by have := (shape o.r ok.r).1; omega)
  have h1 : 1 ≤ 2 ^ (d + 1) := Nat.one_le_two_pow
  have hsl := ok.sib_lt hd; have hsm := ok.slot_le hd; have hF0 := ok.F0; have hF1 := ok.F1
  have hsub : Sub (endR :: edR o d) (cWr o) := by
    intro r hr
    simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨(0x5c200, 0x5c600), by simp [cWr], by simp, by simp⟩
    · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
    · exact ⟨(o.F + 120, o.F + 144), by simp [cWr], le_rfl, le_rfl⟩
    · split
      · exact ⟨(0x2000, 0x2600), by simp [cWr], by simp only; omega, by simp only; omega⟩
      · exact ⟨hbR, by simp [cWr], le_rfl, le_rfl⟩
  have hout : ∀ a, 0x5c200 ≤ a → a + 24 ≤ 0x5c400 → ∀ r ∈ endR :: edR o d, a + 24 ≤ r.1 ∨ r.2 ≤ a := by
    intro a _ _ r hr
    simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · left; exact ‹_›
    · right; simp only; omega
    · left; simp only; omega
    · right; split <;> simp only <;> omega
  refine (Run.seq (fun i as u => u.pc = (if i < 2 ^ (d + 1) then pcO 101 else pcO 141) ∧ u.getReg .x27 = BitVec.ofNat 64 i ∧
    Fr (.x27 :: callerClob) (endR :: edR o d) s u ∧ (Arr u 0x5c400 i fun j => (as.getD j 0).1) ∧
    (o.act → o.sib d < i → Nd u (o.slot d) (as.getD (o.sib d) 0).2)) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu27, hf, harr, hed⟩
    rw [if_pos hi] at hupc
    have hz : u.getReg .x22 ≠ 0#64 := by
      rw [hf.1 _ (by decide), h22]
      exact fun e => (show 0 < 2^(d+1) by positivity).ne' ((ofNat_inj (a := 2^(d+1)) (b := 0) (by omega) (by omega)).mp e)
    refine (Run.andThen (c := 12) (chain_one ok hupc (c.frame ok hf (by decide) hsub) hz hd (by omega) ((hf.1 _ (by decide)).trans h24) ((hf.1 _ (by decide)).trans h25)
      ((hf.1 _ (by decide)).trans h26) hu27 ((hcur i hi).frame hf.2 (by omega) (hout _ (by omega) (by omega)))) ?_).mono (by omega) le_rfl fun _ _ h => h
    rintro t1 b ⟨p1, n1, f1, e1⟩
    obtain ⟨t2, s2, p2, q2, N2, f2⟩ := jF_run p1 (n := 2 ^ (d + 1)) (by omega) hs16 (by positivity) n1 ((f1.1 _ (by decide)).trans hu27)
      (by rw [f1.1 _ (by decide), hf.1 _ (by decide)]; exact h22)
    have f1' : Fr (.x27 :: callerClob) (endR :: edR o d) u t1 := f1.weaken (by decide) (by split <;> simp [Sub, edR])
    have f2' : Fr (.x27 :: callerClob) (endR :: edR o d) t1 t2 := f2.weaken (fun _ h => h) (by
      simp only [Sub, List.mem_singleton, forall_eq]; exact ⟨endR, by simp, by simp, by simp only; omega⟩)
    refine ⟨t2, 12, le_rfl, s2, p2, q2, hf.trans (f1'.trans f2'), ?_, fun ha hs => ?_⟩
    · have harr1 : Arr t1 0x5c400 i fun j => (as.getD j 0).1 := harr.frame f1.2 (by omega) (by
        intro r hr
        split at hr
        · simp only [edR, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl | rfl
          · right; simp
          · left; simp only; omega
          · right; split <;> simp only <;> omega
        · simp only [List.mem_singleton] at hr; subst hr; right; simp)
      exact harr1.push hl (by omega) N2 f2.2 (by simp)
    · have hend : ∀ r ∈ [(0x5c400 + 32 * i, 0x5c400 + 32 * i + 24)], o.slot d + 24 ≤ r.1 ∨ r.2 ≤ o.slot d := by simp; omega
      rw [getD_push]
      rcases (show o.sib d < i ∨ i = o.sib d by omega) with h | h
      · rw [if_pos (by omega)]
        refine ((hed ha h).frame f1.2 (by omega) ?_).frame f2.2 (by omega) hend
        rw [if_neg (by omega)]; simp; omega
      · rw [if_neg (by omega), if_pos (by omega)]
        exact (e1 ha h).frame f2.2 (by omega) hend
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h27, Fr.refl _ _ _, fun j hj => absurd hj (by omega), fun _ h => absurd h (by omega)⟩
  · rintro t as ⟨hl, h1, _, h3, h4, h5⟩
    exact ⟨hl, by simpa using h1, h3, h4, fun h => h5 h hsl⟩

/-! ### The parents -/

bbo_block pA 143 5
bbo_block pTest 148 1
bbo_block pE 157 2
bbo_block pF 159 2

theorem pA_run {o : Own} (ok : o.Ok) {d j : Nat} {a b : Node} (hpc : s.pc = pcO 143) (c : Ctx o s) (hd : d < roundL o.r) (hp : 0 < d) (hj : j < 8)
    (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (ha : Nd s (0x5c400 + 32 * (2 * j)) a) (hb : Nd s (0x5c400 + 32 * (2 * j + 1)) b) :
    ∃ t, Steps emuSignImage s 21 21 t ∧ t.pc = NAT_PC_hash_merge_m ∧ t.getReg .x1 = pcO 157 ∧ t.getReg .x10 = packHdr0 0 KIND_BGS_NODE o.r j d 0 0 ∧
      t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 o.pos 0 o.ow) ∧ NodeRegs t .x12 .x13 .x14 a ∧ NodeRegs t .x15 .x16 .x17 b ∧ Fr callerClob [] s t := by
  have h1 := ok.r; have h2 := (shape o.r ok.r).1
  have run := blk pA (by decide) hpc trivial
  let u := pA.res.toState s
  have loads := searchStep ownerLoad (by decide) (s := u) rfl (by
    ev [u, ownerLoad.res, pA.res, h27, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega))
  let v := ownerLoad.res.toState u
  have test := blk pTest (by decide) (s := v) (by ev [v,u,ownerLoad.res,pA.res]; decide) trivial
  let z := pTest.res.toState v
  have call := blk pHeader (by decide) (s := z) (by
    have nz : BitVec.ofNat 64 d ≠ 0#64 := fun e => hp.ne' ((ofNat_inj (a := d) (b := 0) (by omega) (by omega)).mp e)
    ev [z,pTest.res,v,u,ownerLoad.res,pA.res,h24,beq_iff_eq,nz,if_false] <;> rfl) trivial
  have ft : Fr callerClob [] v z := frR rfl rfl _
  have fa : Fr callerClob [] s u := frR rfl rfl _
  have fb : Fr callerClob [] u v := frR rfl rfl _
  refine ⟨_, ((run.trans loads).trans test).trans call, rfl, rfl, ?_, c.x20, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ((fa.trans fb).trans ft).trans (frR rfl rfl _)⟩
  · have tagged : ∀ r < 16, BitVec.ofNat 64 r <<< 12 + 1280#64 = BitVec.ofNat 64 (5*256) ||| BitVec.ofNat 64 r <<< 12 := by decide +kernel
    ev [pHeader.res, z, pTest.res, v, ownerLoad.res, u, pA.res, Result.toState_getMem, memEval, h27, h24, c.x8, tagged o.r (by omega)]; exact hdr (k := 5) (j := j) (by decide) (by omega) (by omega) (by omega)
  · ev [pHeader.res, z, pTest.res, v, ownerLoad.res, u, pA.res, Result.toState_getMem, memEval, h27, shl_nat, bv_ofNat_add]; exact ha.w0 (by omega)
  · ev [pHeader.res, z, pTest.res, v, ownerLoad.res, u, pA.res, Result.toState_getMem, memEval, h27, shl_nat, bv_ofNat_add]; exact ha.w1 (by omega)
  · ev [pHeader.res, z, pTest.res, v, ownerLoad.res, u, pA.res, Result.toState_getMem, memEval, h27, shl_nat, bv_ofNat_add]; exact ha.w2 (by omega)
  · ev [pHeader.res, z, pTest.res, v, ownerLoad.res, u, pA.res, Result.toState_getMem, memEval, h27, shl_nat, bv_ofNat_add]; exact hb.w0 (by omega)
  · ev [pHeader.res, z, pTest.res, v, ownerLoad.res, u, pA.res, Result.toState_getMem, memEval, h27, shl_nat, bv_ofNat_add]; exact hb.w1 (by omega)
  · ev [pHeader.res, z, pTest.res, v, ownerLoad.res, u, pA.res, Result.toState_getMem, memEval, h27, shl_nat, bv_ofNat_add]; exact hb.w2 (by omega)

/-- Reduce the answer. -/
theorem pRed_run {x : BitVec 256} (hpc : s.pc = pcO 157) (hx : HoutAt s x) (xp : s.getReg .x12 = ADDR_HOUT) :
    ∃ t, Steps emuSignImage s 14 17 t ∧ t.pc = pcO 159 ∧ NodeRegs t .x10 .x11 .x12 (chainNodeOf x) ∧ Fr callerClob [] s t := by
  have s2 := blk pE (by decide) hpc trivial
  have f2 : Fr callerClob [] s (pE.res.toState s) := frR rfl rfl _
  obtain ⟨t3, s3, p3, n3, f3⟩ := c1Call (s := pE.res.toState s) (R := pcO 159) rfl (by ev [pE.res]; decide) rfl xp fun i hi => (f2.2 _ (by simp)).trans (hx i hi)
  exact ⟨_, (s2.trans s3).of_eq rfl rfl, p3, n3, f2.trans f3⟩

theorem pF_run {j n : Nat} {nd : Node} (hpc : s.pc = pcO 159) (hj : j < 16) (hn : n ≤ 16) (h : NodeRegs s .x10 .x11 .x12 nd)
    (h27 : s.getReg .x27 = BitVec.ofNat 64 j) (h22 : s.getReg .x22 = BitVec.ofNat 64 n) (hnz : s.getReg .x24 ≠ 0#64) :
    ∃ t, Steps emuSignImage s 11 11 t ∧ t.pc = (if j + 1 < n then pcO 143 else pcO 163) ∧ t.getReg .x27 = BitVec.ofNat 64 (j + 1) ∧
      Nd t (0x5c200 + 32 * j) nd ∧ Fr (.x27 :: callerClob) [(0x5c200 + 32 * j, 0x5c200 + 32 * j + 24)] s t := by
  have a := blk pF (by decide) hpc trivial
  let u := pF.res.toState s
  have b := blk ownerStore (by decide) (s := u) rfl (by
    ev [ownerStore.res, u, pF.res, h27, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega))
  let v := ownerStore.res.toState u
  have gate := blk pGate (by decide) (s := v) (by ev [v,u,ownerStore.res,pF.res]; decide) trivial
  let z := pGate.res.toState v
  have step := blk pNext (by decide) (s := z) (by ev [z,pGate.res,v,u,ownerStore.res,pF.res,beq_iff_eq,hnz,if_false] <;> rfl) trivial
  have fg : Fr (.x27 :: callerClob) [(0x5c200+32*j,0x5c200+32*j+24)] v z := frR rfl rfl _
  have hm := store3 (s := u) (t := v) (a := 0x5c200 + 32 * j) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [u, pF.res, h27, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [u, pF.res, h27, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [u, pF.res, h27, shl_nat, bv_ofNat_add]; congr 1; omega) h.1 h.2.1 h.2.2
  have fa : Fr (.x27 :: callerClob) [(0x5c200+32*j,0x5c200+32*j+24)] s u := frR rfl rfl _
  have fb : Fr (.x27 :: callerClob) [(0x5c200+32*j,0x5c200+32*j+24)] u v := ⟨SymState.regsPreserved rfl u _, hm.2⟩
  refine ⟨_, ((a.trans b).trans gate).trans step, ?_, ?_, hm.1, ((fa.trans fb).trans fg).trans (frR rfl rfl _)⟩
  · ev [pNext.res, z,pGate.res,v, ownerStore.res, u, pF.res, h27, h22, bv_ofNat_add, ult_nat (show j + 1 < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega), decide_eq_true_eq]
  · ev [pNext.res, z,pGate.res,v, ownerStore.res, u, pF.res, h27, bv_ofNat_add]

theorem nodes_run {o : Own} (ok : o.Ok) {d : Nat} {ends : List Node} (hpc : s.pc = pcO 143) (c : Ctx o s) (hd : d < roundL o.r) (hp : 0 < d)
    (h22 : s.getReg .x22 = BitVec.ofNat 64 (2 ^ d)) (h24 : s.getReg .x24 = BitVec.ofNat 64 d) (h27 : s.getReg .x27 = BitVec.ofNat 64 0)
    (hends : Arr s 0x5c400 (2 ^ (d + 1)) fun j => ends.getD j 0) :
    Run s (seqM (fun p => ftsNodeM o.pos o.r o.ow d p (ends.getD (2 * p) 0) (ends.getD (2 * p + 1) 0)) (2 ^ d) 0) (2 ^ d * 72) (2 ^ d * 1) fun t as =>
      as.length = 2 ^ d ∧ t.pc = pcO 163 ∧ Fr (.x27 :: callerClob) [hbR, (0x5c200, 0x5c400)] s t ∧ Arr t 0x5c200 (2 ^ d) fun j => as.getD j 0 := by
  have hL := (shape o.r ok.r).1
  have hs8 : 2 ^ d ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
  have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  have h2d : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; omega
  refine (Run.seq (fun i as u => u.pc = (if i < 2 ^ d then pcO 143 else pcO 163) ∧ u.getReg .x27 = BitVec.ofNat 64 i ∧
    Fr (.x27 :: callerClob) [hbR, (0x5c200, 0x5c400)] s u ∧ Arr u 0x5c200 i fun j => as.getD j 0) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu27, hf, harr⟩
    rw [if_pos hi] at hupc
    have hE : Arr u 0x5c400 (2 ^ (d + 1)) fun j => ends.getD j 0 := hends.frame hf.2 (by omega) (by simp)
    have c0 : Ctx o u := c.frame ok hf (by decide) (by simp [Sub, cWr])
    obtain ⟨t1, s1, p1, ra1, a1, b1, c1, d1, f1⟩ := pA_run ok hupc c0 hd hp (by omega) ((hf.1 _ (by decide)).trans h24) hu27 (hE (2 * i) (by omega)) (hE (2 * i + 1) (by omega))
    refine (Run.steps s1 le_rfl (Run.bind (mergeCall p1 (R := pcO 157) (by rw [ra1]; decide) _ _ _ _ _ _ _ a1 b1 c1 d1) (K' := 20 + 11) (B' := 0)
      fun t2 x h2 => ?_)).mono (by omega) le_rfl fun _ _ h => h
    obtain ⟨p2, o2, xp, f2⟩ := h2
    have hid : ∀ r ∈ callerClob, r ∈ callerClob := fun _ h => h
    have f12 : Fr callerClob [hbR] u t2 := (f1.weaken hid (by simp [Sub])).trans f2
    obtain ⟨t3, s3, p3, n3, f3⟩ := pRed_run p2 o2 xp
    have f13 : Fr callerClob [hbR] u t3 := f12.trans (f3.weaken hid (by simp [Sub]))
    obtain ⟨t5, s5, p5, q5, n5, f5⟩ := pF_run p3 (n := 2 ^ d) (by omega) (by omega) n3 ((f13.1 _ (by decide)).trans hu27)
      (by rw [f13.1 _ (by decide), hf.1 _ (by decide)]; exact h22) (by
        rw [f13.1 _ (by decide), hf.1 _ (by decide), h24]
        exact fun e => hp.ne' ((ofNat_inj (a := d) (b := 0) (by omega) (by omega)).mp e))
    have f15 : Fr (.x27 :: callerClob) [hbR, (0x5c200 + 32 * i, 0x5c200 + 32 * i + 24)] u t5 :=
      (f13.weaken (by decide) (by simp [Sub])).trans (f5.weaken (fun _ h => h) (by simp [Sub]))
    refine (Run.steps s3 (by decide) (Run.steps s5 le_rfl (Run.ret ⟨p5, q5, hf.trans (f15.weaken (fun _ h => h) ?_), ?_⟩))).mono (by omega) le_rfl fun _ _ h => h
    · simp [Sub]; omega
    · exact harr.push (f := id) hl (by omega) n5 f15.2 (by simp)
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h27, Fr.refl _ _ _, fun j hj => absurd hj (by omega)⟩
  · rintro t as ⟨hl, h1, _, h3, h4⟩
    exact ⟨hl, by simpa using h1, h3, h4⟩

shrincs_block glTest := symRun {} ((NAT_CODE_glDispatch.drop 0).take 3) 0x2b8c#64 40
shrincs_block glRead := symRun {} ((NAT_CODE_glRead.drop 0).take 2) 0x2b98#64 40
shrincs_block glLoads := symRun {} NAT_CODE_glLoads 0x1e88#64 40

theorem gl_dispatch {r bc x : Nat} (hpc : s.pc = pcO 77) (hr : r < 14)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 r) (h23 : s.getReg .x23 = BitVec.ofNat 64 bc)
    (h24 : s.getReg .x27 = BitVec.ofNat 64 x) :
    ∃ t, Steps emuSignImage s 3 3 t ∧ t.pc = (if 2 ≤ r then 0x2b98#64 else pcO 82) ∧
      t.getReg .x5 = BitVec.ofNat 64 (bc + x) ∧ (r < 2 → t.getReg .x6 = 1#64) ∧ Fr callerClob [] s t := by
  have st := symRun_sound glTest (CodeAt.sub codeAt_NAT_glDispatch 0 3 (by decide)) s hpc trivial
  refine ⟨_, st, ?_, ?_, ?_, frR rfl rfl _⟩
  · ev [glTest.res, h8]
    clear * - hr; revert r; decide +kernel
  · ev [glTest.res, h23, h24, bv_ofNat_add]

  · intro h
    ev [glTest.res, h8]
    clear * - h; revert r; decide +kernel

bbo_block glA 82 3
bbo_block glH 85 3
bbo_block glTail 151 6
bbo_block glB 157 2
bbo_block glEnter 159 2
bbo_block glExit 88 1

/-- Load a pair of tops and call `hash_merge_m`. -/
theorem glA_run {r w bc x src : Nat} {a b : Node} (hpc : s.pc = pcO 82) (hr : r < 2) (h6 : s.getReg .x6 = 1#64) (hx : x < 16) (h8 : s.getReg .x8 = BitVec.ofNat 64 r)
    (h18 : s.getReg .x18 = BitVec.ofNat 64 src) (h20 : s.getReg .x20 = BitVec.ofNat 64 w) (h5 : s.getReg .x5 = BitVec.ofNat 64 (bc + x))
    (h24 : s.getReg .x27 = BitVec.ofNat 64 x) (hz : s.getReg .x24 = 0#64) (hs8 : src % 8 = 0) (hs : src + 64 * (bc + x) + 64 ≤ 0x1000000)
    (ha : Nd s (src + 64 * (bc + x)) a) (hb : Nd s (src + 64 * (bc + x) + 32) b) :
    ∃ t, Steps emuSignImage s 19 19 t ∧ t.pc = NAT_PC_hash_merge_m ∧ t.getReg .x1 = pcO 157 ∧ t.getReg .x10 = packHdr0 0 KIND_BGS_LEAF r x 0 0 0 ∧
      t.getReg .x11 = BitVec.ofNat 64 w ∧ NodeRegs t .x12 .x13 .x14 a ∧ NodeRegs t .x15 .x16 .x17 b ∧ Fr callerClob [] s t := by
  have sa := blk glA (by decide) hpc trivial
  let u := glA.res.toState s
  have loads := searchStep ownerLoad (by decide) (s := u) rfl (by
    ev [u, ownerLoad.res, glA.res, h18, h5, shl_nat, bv_ofNat_add]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact av8 (by omega) (by omega))
  let v := ownerLoad.res.toState u
  have sh := blk glH (by decide) (s := v) (by ev [v,u,ownerLoad.res,glA.res]; decide) trivial
  let z := glH.res.toState v
  have tail := blk glTail (by decide) (s := z) rfl trivial
  have fz : Fr callerClob [] v z := frR rfl rfl _
  have fa : Fr callerClob [] s u := frR rfl rfl _
  have fb : Fr callerClob [] u v := frR rfl rfl _
  refine ⟨_, ((sa.trans loads).trans sh).trans tail, rfl, rfl, ?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ((fa.trans fb).trans fz).trans (frR rfl rfl _)⟩
  · have d : BitVec.ofNat 64 r <<< 12 + 1024#64 = BitVec.ofNat 64 (4*256) ||| BitVec.ofNat 64 r <<< 12 := by
      clear * - hr; revert r; decide +kernel
    ev [glTail.res,z,glH.res,v,ownerLoad.res,u,glA.res,h8,h24,hz,d]; exact hdr (d := 0) (k := 4) (j := x) (by decide) (by omega) (by omega) (by decide)
  · ev [glTail.res,z,glH.res,v,ownerLoad.res,u,glA.res,h20]
  · ev [glTail.res,z,glH.res,v,ownerLoad.res,u, glA.res,Result.toState_getMem,memEval, h18, h5, shl_nat, bv_ofNat_add]; exact ha.w0 (by omega)
  · ev [glTail.res,z,glH.res,v,ownerLoad.res,u, glA.res,Result.toState_getMem,memEval, h18, h5, shl_nat, bv_ofNat_add]; exact ha.w1 (by omega)
  · ev [glTail.res,z,glH.res,v,ownerLoad.res,u, glA.res,Result.toState_getMem,memEval, h18, h5, shl_nat, bv_ofNat_add]; exact ha.w2 (by omega)
  · ev [glTail.res,z,glH.res,v,ownerLoad.res,u, glA.res,Result.toState_getMem,memEval, h18, h5, shl_nat, bv_ofNat_add]; exact hb.w0 (by omega)
  · ev [glTail.res,z,glH.res,v,ownerLoad.res,u, glA.res,Result.toState_getMem,memEval, h18, h5, shl_nat, bv_ofNat_add]; exact hb.w1 (by omega)
  · ev [glTail.res,z,glH.res,v,ownerLoad.res,u, glA.res,Result.toState_getMem,memEval, h18, h5, shl_nat, bv_ofNat_add]; exact hb.w2 (by omega)

/-- Write one leaf and increment the index. Both guard and ordinary leaves use this block. -/
theorem leafStore_run {x : Nat} {nd : Node} {R : Word} (hpc : s.pc = pcO 165) (hx : x < 16)
    (h : NodeRegs s .x10 .x11 .x12 nd) (h24 : s.getReg .x27 = BitVec.ofNat 64 x)
    (h5 : s.getReg .x5 = 0x5c000#64) (hR : s.getReg .x1 &&& ~~~1#64 = R) :
    ∃ t, Steps emuSignImage s 7 7 t ∧ t.pc = R ∧ t.getReg .x27 = BitVec.ofNat 64 (x + 1) ∧
      Nd t (0x5c200 + 32 * x) nd ∧ Fr (.x27 :: callerClob) [(0x5c200 + 32*x, 0x5c200 + 32*x+24)] s t := by
  have hm := store3 (s := s) (t := ownerStore.res.toState s) (a := 0x5c200 + 32 * x) (nd := nd) (fun _ => rfl) (by omega)
    (by ev [h5, h24, shl_nat, bv_ofNat_add]; congr 1; omega) (by ev [h5, h24, shl_nat, bv_ofNat_add]; congr 1; omega)
    (by ev [h5, h24, shl_nat, bv_ofNat_add]; congr 1; omega) h.1 h.2.1 h.2.2
  refine ⟨ownerStore.res.toState s, blk ownerStore (by decide) hpc ?_, hR, ?_, hm.1, SymState.regsPreserved rfl s _, hm.2⟩
  · ev [ownerStore.res, h5, h24, shl_nat, bv_ofNat_add]
    refine ⟨?_,?_,?_⟩ <;> exact av8 (by omega) (by omega)
  · ev [ownerStore.res,h24,bv_ofNat_add]

/-- Store the leaf and close the loop. -/
theorem glC_run {x n : Nat} {nd : Node} (hpc : s.pc = pcO 159) (hx : x < 16) (hn : n ≤ 16) (h : NodeRegs s .x10 .x11 .x12 nd)
    (h24 : s.getReg .x27 = BitVec.ofNat 64 x) (h25 : s.getReg .x25 = BitVec.ofNat 64 n) (hz : s.getReg .x24 = 0#64) :
    ∃ t, Steps emuSignImage s 11 11 t ∧ t.pc = (if x + 1 < n then pcO 77 else pcO 89) ∧ t.getReg .x27 = BitVec.ofNat 64 (x + 1) ∧
      Nd t (0x5c200 + 32 * x) nd ∧ Fr (.x27 :: callerClob) [(0x5c200 + 32 * x, 0x5c200 + 32 * x + 24)] s t := by
  have sa := blk glEnter (by decide) hpc trivial
  have fa : Fr (.x27 :: callerClob) [(0x5c200 + 32*x, 0x5c200 + 32*x+24)] s (glEnter.res.toState s) := frR rfl rfl _
  obtain ⟨u,su,pu,u24,nu,fu⟩ := leafStore_run (s := glEnter.res.toState s) (nd := nd) (R := pcO 161)
    rfl hx ⟨h.1,h.2.1,h.2.2⟩ h24 rfl (by ev [glEnter.res]; decide)
  have gate := blk pGate (by decide) pu trivial
  let z := pGate.res.toState u
  have uz := (fu.1 .x24 (by decide)).trans ((fa.1 .x24 (by decide)).trans hz)
  have s2 := blk glExit (by decide) (s := z) (by ev [z,pGate.res,uz,beq_iff_eq,if_true] <;> rfl) trivial
  have fg : Fr (.x27 :: callerClob) [(0x5c200 + 32*x,0x5c200 + 32*x+24)] u z := frR rfl rfl _
  have u25 := (fu.1 .x25 (by decide)).trans h25
  refine ⟨_, ((sa.trans su).trans gate).trans s2, ?_, u24, ⟨nu.1,nu.2.1,nu.2.2⟩,
    ((fa.trans fu).trans fg).trans (frR rfl rfl _)⟩
  ev [glExit.res, z,pGate.res,u24, u25, ult_nat (show x+1 < 2^64 by omega) (show n < 2^64 by omega), decide_eq_true_eq]
  rfl

abbrev curR : Nat × Nat := (0x5c200, 0x5c400)

theorem gl_loop {r ow L pos src bc : Nat} {tops : List (Node × Node)} (hpc : s.pc = pcO 77) (hr : r < 2) (hL : L ≤ 4)
    (h8 : s.getReg .x8 = BitVec.ofNat 64 r) (h18 : s.getReg .x18 = BitVec.ofNat 64 src) (h20 : s.getReg .x20 = BitVec.ofNat 64 (bgsWord1 pos 0 ow))
    (h23 : s.getReg .x23 = BitVec.ofNat 64 bc) (h24 : s.getReg .x27 = BitVec.ofNat 64 0) (h25 : s.getReg .x25 = BitVec.ofNat 64 (2 ^ L)) (hz : s.getReg .x24 = 0#64)
    (hs8 : src % 8 = 0) (hs : src + 64 * (bc + 16) ≤ 0x1000000) (hlo : 0x5c400 ≤ src) (hch : ∀ x < 2 ^ L, child r ow x = bc + x)
    (ht : ∀ x < 2 ^ L, Nd s (src + 64 * (bc + x)) (tops.getD (bc + x) 0).1 ∧ Nd s (src + 64 * (bc + x) + 32) (tops.getD (bc + x) 0).2) :
    Run s (seqM (fun x => do
        let t := tops.getD (child r ow x) 0
        let ans ← hQuery (wireBgsMerge pos r ow x t.1 t.2)
        pure (chainNodeOf ans, (0 : Node))) (2 ^ L) 0) (2 ^ L * 70) (2 ^ L * 1)
      fun t as => as.length = 2 ^ L ∧ t.pc = pcO 89 ∧ Fr (.x27 :: callerClob) [hbR, curR] s t ∧ Arr t 0x5c200 (2 ^ L) fun j => (as.getD j 0).1 := by
  have hL16 : 2 ^ L ≤ 16 := Nat.pow_le_pow_right (by decide) hL
  have h1L : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  refine (Run.seq (fun i as u => u.pc = (if i < 2 ^ L then pcO 77 else pcO 89) ∧ u.getReg .x27 = BitVec.ofNat 64 i ∧
    Fr (.x27 :: callerClob) [hbR, curR] s u ∧ Arr u 0x5c200 i fun j => (as.getD j 0).1) ?_ ?_).mono le_rfl le_rfl ?_
  · rintro i as u hi hl ⟨hupc, hu24, hf, harr⟩
    rw [if_pos hi] at hupc
    have hm : MemEqOutside [hbR, curR] s u := hf.2
    have hfr : ∀ a, 0x5c400 ≤ a → ∀ r ∈ [hbR, curR], a + 24 ≤ r.1 ∨ r.2 ≤ a := by
      intro a ha r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> right <;> simp only <;> omega
    obtain ⟨v, sv, pv, v5, v6, fv⟩ := gl_dispatch hupc (by omega) ((hf.1 _ (by decide)).trans h8) ((hf.1 _ (by decide)).trans h23) hu24
    rw [if_neg (by omega)] at pv
    have fw := fv
    have hm' := hm.trans (fw.weaken (cl' := callerClob) (fun _ h => h) (by simp [Sub])).2
    obtain ⟨t1, sa, p1, ra1, a1, b1, c1, d1, fa⟩ := glA_run (s := v) pv hr (v6 hr) (by omega)
      ((fw.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans h8)) ((fw.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans h18))
      ((fw.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans h20)) v5 ((fw.1 _ (by decide)).trans hu24) ((fw.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans hz)) hs8 (by omega)
      ((ht i hi).1.frame hm' (by omega) (hfr _ (by omega))) ((ht i hi).2.frame hm' (by omega) (hfr _ (by omega)))
    have s1 : Steps emuSignImage u 22 22 t1 := sv.trans sa
    have f1 := fw.trans fa
    simp only [hch i hi]
    refine (Run.steps s1 le_rfl (Run.bind (mergeCall p1 (R := pcO 157) (by rw [ra1]; decide) _ _ _ _ _ _ _ a1 b1 c1 d1) (K' := 1 + 1 + 15 + 11) (B' := 0)
      fun t2 x h2 => ?_)).mono (by omega) le_rfl fun _ _ h => h
    obtain ⟨p2, o2, xp, f2⟩ := h2
    have s3 := blk glB (by decide) p2 trivial
    have f3 : Fr callerClob [] t2 (glB.res.toState t2) := frR rfl rfl _
    obtain ⟨t4, s4, p4, n4, f4⟩ := c1Call (s := glB.res.toState t2) (R := pcO 159) (x := x) rfl (by ev [glB.res]; decide) rfl xp (fun i hi => (f3.2 _ (by simp)).trans (o2 i hi))
    have f14 : Fr callerClob [hbR] u t4 := by
      refine (((f1.weaken (fun _ h => h) ?_).trans f2).trans (f3.weaken (fun _ h => h) ?_)).trans (f4.weaken (fun _ h => h) ?_) <;> simp [Sub]
    obtain ⟨t5, s5, p5, q5, n5, f5⟩ := glC_run p4 (n := 2 ^ L) (by omega) hL16 n4 ((f14.1 _ (by decide)).trans hu24)
      ((f14.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans h25)) ((f14.1 _ (by decide)).trans ((hf.1 _ (by decide)).trans hz))
    have f15 : Fr (.x27 :: callerClob) [hbR, (0x5c200 + 32 * i, 0x5c200 + 32 * i + 24)] u t5 :=
      (f14.weaken (by decide) (by simp [Sub])).trans (f5.weaken (fun _ h => h) (by simp [Sub]))
    refine (Run.steps s3 (by decide) (Run.steps s4 (by decide) (Run.steps s5 le_rfl (Run.ret ⟨p5, q5, hf.trans (f15.weaken (fun _ h => h) ?_), ?_⟩)))).mono (by decide) le_rfl fun _ _ h => h
    · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact ⟨hbR, by simp, le_rfl, le_rfl⟩
      · exact ⟨curR, by simp, by simp, by simp only; omega⟩
    · exact harr.push hl (by omega) n5 f15.2 fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp
  · exact ⟨by rw [if_pos (by omega)]; exact hpc, h24, Fr.refl _ _ _, fun j hj => absurd hj (by omega)⟩
  · rintro t as ⟨hl, h1, _, h3, h4⟩
    exact ⟨hl, by simpa using h1, h3, h4⟩


/-- Read one middle-round leaf from the row, before the common store. -/
theorem lookup_run {r ow bc x : Nat} {n : Node} (hr : r < 14) (hm : 2 ≤ r) (how : ow < 512)
    (ht : bc + x < 512) (hpc : s.pc = pcO 77) (h8 : s.getReg .x8 = BitVec.ofNat 64 r)
    (h9 : s.getReg .x9 = BitVec.ofNat 64 ow) (h23 : s.getReg .x23 = BitVec.ofNat 64 bc)
    (h24 : s.getReg .x27 = BitVec.ofNat 64 x) (mem : Nd s (0xb0000 + 256 * (bc+x) + 32 * smLane ow) n) :
    ∃ t, Steps emuSignImage s 14 14 t ∧ t.pc = pcO 159 ∧ NodeRegs t .x10 .x11 .x12 n ∧ Fr callerClob [] s t := by
  obtain ⟨u, su, pu, u5, _, fu⟩ := gl_dispatch hpc hr h8 h23 h24
  rw [if_pos hm] at pu
  have u9 := (fu.1 _ (by decide)).trans h9
  unfold smLane at mem
  have a := mem.frame fu.2 (by omega) (by simp)
  have ss := symRun_sound glRead (CodeAt.sub codeAt_NAT_glRead 0 2 (by decide)) u pu trivial
  have st := symRun_sound glLoads codeAt_NAT_glLoads (glRead.res.toState u) rfl (by
    ev [glLoads.res, glRead.res, u5, u9, shr_nat 6 (show ow < 2^64 by omega), shl_nat, bv_ofNat_add]
    refine ⟨?_,?_,?_⟩ <;> exact av8 (by omega) (by omega))
  refine ⟨_, (su.trans ss).trans st, rfl, ⟨?_,?_,?_⟩, (fu.trans (frR (r := glRead.res) rfl rfl _)).trans (frR rfl rfl _)⟩
  all_goals ev [glLoads.res, glRead.res, u5, u9, shr_nat 6 (show ow < 2^64 by omega), shl_nat, bv_ofNat_add]
  exact a.w0 (by omega)
  exact a.w1 (by omega)
  exact a.w2 (by omega)

theorem lookup_loop {r ow bc : Nat} {mg : List (List Node)} (hr : r < 14) (hm : 2 ≤ r) (how : ow < 512)
    (hch : ∀ x < 2 ^ roundL r, child r ow x = bc + x) (row : RowAt s r mg)
    (hpc : s.pc = pcO 77) (h8 : s.getReg .x8 = BitVec.ofNat 64 r) (h9 : s.getReg .x9 = BitVec.ofNat 64 ow)
    (h23 : s.getReg .x23 = BitVec.ofNat 64 bc) (h24 : s.getReg .x27 = 0#64)
    (h25 : s.getReg .x25 = BitVec.ofNat 64 (2 ^ roundL r)) (hz : s.getReg .x24 = 0#64) :
    Run s (pure ((List.range (2 ^ roundL r)).map fun x => ((mg.getD (child r ow x) []).getD (smLane ow) 0, (0 : Node))))
      (2 ^ roundL r * 70) 0 fun t as => as.length = 2 ^ roundL r ∧ t.pc = pcO 89 ∧
        Fr (.x27 :: callerClob) [hbR, curR] s t ∧ Arr t 0x5c200 (2 ^ roundL r) fun j => (as.getD j 0).1 := by
  let N := 2 ^ roundL r
  let f := fun x => (mg.getD (child r ow x) []).getD (smLane ow) 0
  have hn : N = 8 := by unfold N roundL; split_ifs <;> first | rfl | omega
  have loop : ∀ i ≤ N, ∃ t, Steps emuSignImage s (i * 25) (i * 25) t ∧ t.pc = (if i < N then pcO 77 else pcO 89) ∧
      t.getReg .x27 = BitVec.ofNat 64 i ∧ Fr (.x27 :: callerClob) [hbR, curR] s t ∧ Arr t 0x5c200 i f := by
    intro i
    induction i with
    | zero => intro _; exact ⟨s, Steps.refl s, by rw [if_pos (by omega)]; exact hpc, h24, Fr.refl _ _ _, fun j hj => by omega⟩
    | succ i ih =>
      intro hi
      obtain ⟨u, su, pu, u24, fu, au⟩ := ih (by omega)
      rw [if_pos (by omega)] at pu
      have hi' : i < N := hi
      have ht : bc + i < 512 := by rw [← hch i hi']; exact Nat.mod_lt _ (by decide)
      have a := nd_iff.mp (row hm hr (bc+i) ht (smLane ow) (by unfold smLane; omega))
      have mem : Nd u (0xb0000 + 256 * (bc+i) + 32 * smLane ow) (f i) := by
        unfold f; rw [hch i hi']; exact a.frame fu.2 (by unfold smLane; omega) (by simp [hbR, curR]; omega)
      obtain ⟨v, sv, pv, nv, fv⟩ := lookup_run hr hm how ht pu ((fu.1 _ (by decide)).trans h8)
        ((fu.1 _ (by decide)).trans h9) ((fu.1 _ (by decide)).trans h23) u24 mem
      obtain ⟨w, sw, pw, w24, nw, fw⟩ := glC_run (x := i) (n := N) pv (by omega) (by omega) nv
        ((fv.1 _ (by decide)).trans u24) ((fv.1 _ (by decide)).trans ((fu.1 _ (by decide)).trans h25)) ((fv.1 _ (by decide)).trans ((fu.1 _ (by decide)).trans hz))
      have fuw := (fv.weaken (by decide) (by simp [Sub])).trans fw
      refine ⟨w, ((su.trans sv).trans sw).of_eq (by omega) (by omega), pw, w24, fu.trans (fuw.weaken (fun _ h => h) ?_), ?_⟩
      · intro a ha; rw [List.mem_singleton] at ha; subst a
        exact ⟨curR, by simp, by simp, by simp only; omega⟩
      · intro j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
        · exact (au j h).frame fuw.2 (by omega) (by simp; omega)
        · exact nw
  obtain ⟨u, su, pu, _, fu, arr⟩ := loop N le_rfl
  rw [if_neg (lt_irrefl _)] at pu
  refine (Run.steps su le_rfl (Run.ret (P := fun t (as : List (Node × Node)) => as.length = N ∧ t.pc = pcO 89 ∧
    Fr (.x27 :: callerClob) [hbR, curR] s t ∧ Arr t 0x5c200 N fun j => (as.getD j 0).1)
    (a := (List.range N).map fun x => (f x, 0)) ⟨by simp, pu, fu, ?_⟩)).mono (by change N * 25 + 0 ≤ N * 70; omega) le_rfl fun _ _ h => h
  intro j hj
  dsimp only
  rw [← List.getElem_eq_getD (h := by simp [hj]), List.getElem_map, List.getElem_range]
  exact arr j hj

end ShrincsGolfCandidate.S2769.Machine.FtsOwn
