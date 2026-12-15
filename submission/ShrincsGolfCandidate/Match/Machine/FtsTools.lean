import ShrincsGolfCandidate.Match.Machine.VmSafe
import ShrincsGolfCandidate.Match.Machine.SgVmSpec
import ShrincsGolfCandidate.Match.Machine.Hash

/-! # Frame and node helpers shared by the owner proofs and the cold tree proofs (`FtsTools.lean`)

Moved verbatim out of `FtsOwner1.lean` (section `Tools`, `frR`, `ev`, `Nd.w*`) so that the cold-guest tree proofs
(`TreeCold*`) do not import the owner proofs. -/


namespace ShrincsGolfCandidate.S2769.Machine.FtsOwn

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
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

end ShrincsGolfCandidate.S2769.Machine.FtsOwn
