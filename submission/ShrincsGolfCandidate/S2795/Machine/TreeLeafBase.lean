import ShrincsGolfCandidate.S2795.Machine.Defs

/-! # Lanes T1 and T2: tools (calls, loops over `seqM`, framing, hidden results) -/

namespace ShrincsGolfCandidate.S2795.Machine.TreeT

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

/-! ### Results that the machine does not keep -/

/-- First query of a computation and what follows it. -/
def headQ {β : Type} : OracleComp HashSpec β → Option (Query × (BitVec 256 → OracleComp HashSpec β))
  | .pure _ => none
  | .liftBind q c => some (q, c)

theorem headQ_query {β : Type} (q : Query) (g : BitVec 256 → OracleComp HashSpec β) :
    headQ ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= g) = some (q, g) := rfl

theorem execSim_query_inv {β : Type} {R : Execution → β → Nat → Nat → Prop} {E : OracleComp HashSpec Execution} {q : Query}
    {g : BitVec 256 → OracleComp HashSpec β} (h : ExecSim R E ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= g)) :
    ∃ f, E = ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= f) ∧
      ∀ a, ExecSim (fun e b blks calls => R e b (q.blocks + blks) (1 + calls)) (f a) (g a) := by
  generalize hp : ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= g) = p at h
  cases h with
  | pure h => exact by have := congrArg headQ hp; rw [headQ_query] at this; exact absurd this (by intro h; cases h)
  | @query_bind _ q' f g' h' =>
    have e := congrArg headQ hp
    rw [headQ_query, headQ_query, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨f, rfl, h'⟩

theorem query_bind_inj {β : Type} {q : Query} {f g : BitVec 256 → OracleComp HashSpec β}
    (h : ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= f) = ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= g)) : f = g :=
  by have e := congrArg headQ h; rw [headQ_query, headQ_query, Option.some.injEq, Prod.mk.injEq] at e; exact e.2

theorem execSim_ghost {α γ β : Type} (g0 : γ) (cont : α × γ → OracleComp HashSpec β) (y : OracleComp HashSpec (α × γ)) :
    ∀ (R : Execution → β → Nat → Nat → Prop) (E : OracleComp HashSpec Execution),
      (∀ g, ExecSim R E ((Prod.fst <$> y) >>= fun a => cont (a, g))) → ExecSim R E (y >>= cont) := by
  induction y using OracleComp.inductionOn with
  | pure x => intro R E h; simpa using h x.2
  | query_bind q k ih =>
    intro R E h
    have h' : ∀ g, ExecSim R E ((HashSpec.query q : OracleComp HashSpec (BitVec 256)) >>= fun v => (Prod.fst <$> k v) >>= fun a => cont (a, g)) := fun g => by
      have := h g; rwa [map_bind, bind_assoc] at this
    obtain ⟨f, hE, _⟩ := execSim_query_inv (h' g0)
    subst hE
    rw [bind_assoc]
    refine ExecSim.query_bind fun a => ih a _ _ fun g => ?_
    obtain ⟨f', hE, h2⟩ := execSim_query_inv (h' g)
    have : f = f' := query_bind_inj hE
    subst this
    exact h2 a

/-- The machine computes the first part of a result; the second part may be anything that the ideal computation knows. -/
theorem simRun_ghost {image : Image} {s : MachineState} {α γ : Type} (g0 : γ) {y : OracleComp HashSpec (α × γ)} {m : Nat}
    {P : MachineState → α → ExecCost → Prop} (h : SimRun image s (Prod.fst <$> y) m P) : SimRun image s y m (fun t x c => P t x.1 c) := by
  classical
  have ex : ∀ a, Out (Prod.fst <$> y) a → ∃ g, Out y (a, g) := fun a ha => ha (fun a => ∃ g, Out y (a, g)) <| by
    rw [map_eq_bind_pure_comp]; exact (Out.all y).bind fun x hx => (show ∃ g, Out y (x.1, g) from ⟨x.2, hx⟩)
  obtain ⟨f, hf1, hf2⟩ : ∃ f : α → γ → γ, (∀ a g, Out (Prod.fst <$> y) a → Out y (a, f a g)) ∧ ∀ a g, Out y (a, g) → f a g = g :=
    ⟨fun a g => if Out y (a, g) then g else if h : ∃ g, Out y (a, g) then h.choose else g, fun a g ha => by
      dsimp only; split_ifs with h1 h2
      · exact h1
      · exact h2.choose_spec
      · exact absurd (ex a ha) h2, fun a g h => if_pos h⟩
  intro fuel hf _ cont R hc
  rw [← PathInv.congr (f := fun b => cont (b.1, f b.1 b.2)) ((Out.all y).mono fun b hb => by rw [hf2 b.1 b.2 hb])]
  exact execSim_ghost g0 (fun b => cont (b.1, f b.1 b.2)) y R _ fun g =>
    h fuel hf (fun a => cont (a, f a g)) R fun t a c hp hs => hc t (a, f a g) c ⟨hp.1, hf1 a g hp.2⟩ hs

/-! ### Costs and loops -/

theorem cost_add {a b : ExecCost} {K K' B B' : Nat} (h : Cost a K B) (h' : Cost b K' B') : Cost (a.add b) (K + K') (B + B') := by
  unfold Cost ExecCost.add at *; constructor <;> simp only [Nat.mul_add] <;> omega

theorem cost_mono {a : ExecCost} {K K' B B' : Nat} (h : Cost a K B) (hK : K ≤ K') (hB : B ≤ B') : Cost a K' B' :=
  ⟨h.1.trans (by omega), h.2.trans hB⟩

theorem cost_steps (k cyc : Nat) : Cost ⟨k, cyc, 0, 0⟩ cyc 0 := ⟨by simp, le_rfl⟩

/-- A loop whose body runs `f i` and keeps the invariant `I`, where `I i xs` holds before round `i`. -/
theorem seqM_run {image : Image} {α : Type} {f : Nat → OracleComp HashSpec α} {I : Nat → List α → MachineState → Prop} {n m K B : Nat}
    (hstep : ∀ i xs s, i < n → I i xs s → SimRun image s (f i) m (fun t a c => I (i + 1) (xs ++ [a]) t ∧ Cost c K B)) :
    ∀ k i xs s, i + k = n → I i xs s → SimRun image s (seqM f k i) (k * m) (fun t as c => I n (xs ++ as) t ∧ Cost c (k * K) (k * B)) := by
  intro k
  induction k with
  | zero =>
    intro i xs s hi hI
    refine (SimRun.of_steps_val [] (Steps.refl s)).conseq (by omega) ?_
    rintro t a c ⟨rfl, rfl, rfl⟩ _
    obtain rfl : i = n := by omega
    exact ⟨by simpa using hI, by simp [Cost]⟩
  | succ k ih =>
    intro i xs s hi hI
    rw [seqM]
    refine (VfCommonHelpers.SimRun.bind_flat (m₂ := k * m) (hstep i xs s (by omega) hI) (fun t a c ⟨h1, h2⟩ _ => ?_)).conseq (by rw [Nat.succ_mul]; omega) (fun _ _ _ h _ => h)
    have h3 := (ih (i + 1) (xs ++ [a]) t (by omega) h1).map (fun as => a :: as)
    rw [map_eq_bind_pure_comp] at h3
    refine h3.conseq le_rfl ?_
    rintro u as c' ⟨as', ⟨h4, h5⟩, rfl⟩ _
    refine ⟨by simpa using h4, cost_mono (cost_add h2 h5) ?_ ?_⟩ <;> rw [Nat.succ_mul] <;> omega

/-- Straight-line steps, then a run. -/
theorem steps_run {image : Image} {s t : MachineState} {k cyc m m' : Nat} {α : Type} {ideal : OracleComp HashSpec α}
    {Q : MachineState → α → ExecCost → Prop} (hs : Steps image s k cyc t)
    (hr : SimRun image t ideal m (fun u a c => Q u a ((ExecCost.mk k cyc 0 0).add c))) (hm : k + m ≤ m') : SimRun image s ideal m' Q :=
  (SimRun.steps_then hs hr).conseq hm (by rintro _ _ _ ⟨_, h, _, rfl⟩ _; exact h)

/-! ### Calls and code pieces -/

theorem call_step {image : Image} {pc target : Word} (h : CallAt image pc target) (s : MachineState) (hpc : s.pc = pc) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = target ∧ t.getReg .x1 &&& ~~~1#64 = pc + 4#64 ∧ RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨w, off, hc, hd, ht⟩ := h
  have hf : fetch image s = some (.base (.JAL .x1 off)) := by
    rw [CodeAt.fetch_at hc 0 w rfl s (by rw [hpc]; exact (BitVec.add_zero pc).symm), hd]
  refine ⟨_, Steps.of_jal_ra hf, by change s.pc + signExtend21 off = target; rw [hpc, ht], ?_, ?_, fun a => VfCommonHelpers.jal_getMem _ _ _ _⟩
  · rw [VfCommonHelpers.jal_getReg_x1, hpc]
    exact bv_ret_align hc 1
  · intro r hr
    exact VfCommonHelpers.jal_getReg_ne _ _ _ (by simpa using hr)

theorem jump_step {image : Image} {pc target : Word} (h : JumpAt image pc target) (s : MachineState) (hpc : s.pc = pc) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = target ∧ RegsPreserved [] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨w, off, hc, hd, ht⟩ := h
  have hf : fetch image s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hc 0 w rfl s (by rw [hpc]; exact (BitVec.add_zero pc).symm), hd]
  exact ⟨_, MemPreds.Steps.of_j hf, by change s.pc + signExtend21 off = target; rw [hpc, ht],
    fun _ _ => MachineState.getReg_setPC, fun _ => MachineState.getMem_setPC⟩

theorem piece {image : Image} {b off off' : Word} {code : List (BitVec 32)} (h : CodeAt image (b + off) code) (idx len : Nat)
    (hlen : idx + len ≤ code.length) (ho : off + BitVec.ofNat 64 (4 * idx) = off') : CodeAt image (b + off') ((code.drop idx).take len) := by
  have := h.piece idx len hlen
  rwa [BitVec.add_assoc, ho] at this

/-! ### Memory outside some ranges -/

/-- Split `∀ rng ∈ [..], ..` and let `omega` finish. -/
macro "mout" : tactic => `(tactic| (
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, BitVec.toNat_add, BitVec.toNat_ofNat] at *
  omega))

theorem memOut_trans {r₁ r₂ r : List (Nat × Nat)} {s t u : MachineState} (h₁ : MemEqOutside r₁ s t) (h₂ : MemEqOutside r₂ t u)
    (e₁ : ∀ a : Word, (∀ rng ∈ r, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → ∀ rng ∈ r₁, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat)
    (e₂ : ∀ a : Word, (∀ rng ∈ r, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) → ∀ rng ∈ r₂, a.toNat < rng.1 ∨ rng.2 ≤ a.toNat) : MemEqOutside r s u :=
  MemEqOutside.trans (h₁.mono e₁) (h₂.mono e₂)

theorem coef_keep {rs : List (Nat × Nat)} {s t : MachineState} {b : Word} {cs : List Nat} (hm : MemEqOutside rs s t) (h : CoefAt s b cs)
    (hb : b = ADDR_COEF_A ∨ b = ADDR_COEF_B) (ho : ∀ rng ∈ rs, b.toNat + 296 ≤ rng.1 ∨ rng.2 ≤ b.toNat) : CoefAt t b cs := by
  have hb' : b.toNat = 0x4100 ∨ b.toNat = 0x4300 := by rcases hb with rfl | rfl <;> decide
  have hl := h.len
  refine ⟨h.pos, h.len, h.lt, fun i hi => ?_, (hm _ fun rng hr => ?_).trans h.last⟩
  · refine (h.mem i hi).of_memEqOutside hm ?_ ?_ ?_ <;> intro rng hr <;> have := ho rng hr <;>
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  · have := ho rng hr; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem wdigs_keep {rs : List (Nat × Nat)} {s t : MachineState} {ds : List Nat} {n : Nat} (hm : MemEqOutside rs s t) (h : WDigs s ds n)
    (hn : n ≤ 22) (ho : ∀ rng ∈ rs, 0x1310 ≤ rng.1 ∨ rng.2 ≤ 0x1260) : WDigs t ds n := fun c hc =>
  (hm _ fun rng hr => by have := ho rng hr; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega).trans (h c hc)

/-! ### Shape of the layers -/

theorem layer_cases {l : Nat} (hl : l < 4) : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega

theorem htL_bd {l : Nat} (hl : l < 4) : 21 ≤ htL l ∧ htL l ≤ 22 ∧ 43 ≤ htW l ∧ htW l ≤ 55 ∧ htL l * (900 + 21 * (htW l - 1)) ≤ 42800 := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem htN_bd {l : Nat} (hl : l < 4) : htN l ≤ 960 := by
  rcases layer_cases hl with rfl | rfl | rfl | rfl <;> decide

theorem merkle_lt (e : Nat) (ans : BitVec 256) : (merkleNodeOf e ans).toNat < CARRY_RADIX := by
  have h1 := (ans.extractLsb' 0 120).isLt
  have h2 : (ans.extractLsb' 128 64).toNat % mHi e < mHi e := Nat.mod_lt _ (mHi_pos e)
  have h3 := mHi_le e
  rw [merkleNodeOf_toNat]
  simp only [CARRY_RADIX, HI_A, LO_A] at *
  omega

theorem htChainM_add (l tree lf ch : Nat) : ∀ a b st nd, htChainM l tree lf ch st (a + b) nd =
    htChainM l tree lf ch st a nd >>= fun mid => htChainM l tree lf ch (st + a) b mid := by
  intro a
  induction a with
  | zero => intro b st nd; simp [htChainM]
  | succ a ih =>
    intro b st nd
    rw [Nat.succ_add]
    simp only [htChainM, bind_assoc]
    refine bind_congr fun ans => ?_
    rw [ih, show st + 1 + a = st + (a + 1) by omega]

end ShrincsGolfCandidate.S2795.Machine.TreeT
