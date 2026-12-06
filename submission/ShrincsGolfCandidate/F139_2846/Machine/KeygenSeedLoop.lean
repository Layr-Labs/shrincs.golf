import ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedAdvance
import ShrincsGolfCandidate.F139_2846.Machine.KeygenIdeal

namespace ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.KeygenChainStep
open ShrincsGolfCandidate.F139_2846.Machine.KeygenSeeds
open ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedAdvance

set_option maxRecDepth 8000

structure SeedState (s : MachineState) (p : Word) (seed : Node) (lf j : Nat) : Prop where
  ptr : s.getReg .x7 = p + 24#64
  request : s.getReg .x17 = 0x1000#64
  answer : s.getReg .x12 = 0x1180#64
  mask : s.getReg .x16 = 0x00ffffffffffffff#64
  digitMask : s.getReg .x15 = 0x7f00000000000000#64
  ctr : s.getReg .x14 = BitVec.ofNat 64 (2 * j)
  pair : s.getReg .x13 = BitVec.ofNat 64 (j * 2 ^ 24)
  stride : s.getReg .x29 = 0x1000000#64
  limit : s.getReg .x28 = 20#64
  base : s.getReg .x6 = w0PrfWotsPair 3 lf 0
  seed0 : s.getMem 0#64 = seed.1
  seed1 : s.getMem 8#64 = seed.2

abbrev clobbers : List Reg := [.x5, .x7, .x10, .x11, .x13, .x14, .x30]

abbrev frame (p : Word) (n : Nat) : List (Nat × Nat) :=
  [(0x1000, 0x1040), (0x1180, 0x11a0), (p.toNat, p.toNat + 48 * n)]

def PairAt (s : MachineState) (p : Word) (pair : BitVec 256) : Prop :=
  SlotAt s p (seedNodeCFromPair pair 0) ∧ SlotAt s (p + 24#64) (seedNodeCFromPair pair 1)

def PairsAt (s : MachineState) (p : Word) {n : Nat} (pairs : Fin n → BitVec 256) : Prop :=
  ∀ j, PairAt s (p + BitVec.ofNat 64 (48 * j.val)) (pairs j)

private theorem pairRegister_next (j : Nat) :
    BitVec.ofNat 64 (j * 2 ^ 24) + 0x1000000#64 = BitVec.ofNat 64 ((j + 1) * 2 ^ 24) := by
  rw [show (0x1000000#64 : Word) = BitVec.ofNat 64 (2 ^ 24) from rfl, bv_ofNat_add]
  apply congrArg (BitVec.ofNat 64)
  omega

private theorem counter_next (j : Nat) :
    BitVec.ofNat 64 (2 * j) + 2#64 = BitVec.ofNat 64 (2 * (j + 1)) := by
  rw [show (2#64 : Word) = BitVec.ofNat 64 2 from rfl, bv_ofNat_add]
  apply congrArg (BitVec.ofNat 64)
  omega

private theorem seedMem (p : Word) (n : Nat) (hl : 0x1320 ≤ p.toNat)
    {s t : MachineState} (hm : MemEqOutside (frame p n) s t) (w : Word)
    (hw : w.toNat < 0x1000) : t.getMem w = s.getMem w := by
  apply hm
  intro rng hr
  simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> left <;> simp <;> omega

theorem pair_step (s : MachineState) (p : Word) (seed : Node) (lf j : Nat)
    (hpc : s.pc = 0x15a0#64) (hp : PairValid p) (hj : j < 10)
    (hState : SeedState s p seed lf j) :
    SimRun keygenImage s (qQuery (reqPrfWotsPair 3 lf j 0 seed)) 41
      (fun t ans c =>
        t.pc = (if j + 1 < 10 then 0x15a0#64 else 0x1644#64) ∧
        PairAt t p ans ∧ SeedState t (p + 48#64) seed lf (j + 1) ∧
        RegsPreserved clobbers s t ∧ MemEqOutside (frame p 1) s t ∧
        c = ⟨41, 170, 1, 1⟩) := by
  have hHash := hash_pair s seed lf j hj hpc hState.request hState.answer
    hState.base hState.pair hState.seed0 hState.seed1
  refine hHash.then_steps_var (M := 26) ?_
  rintro t a c ⟨htPc, ha0, ha1, ha2, ha3, htReg, htMem, rfl⟩ _
  obtain ⟨u, huSteps, huPc, hu0, hu1, huPtr, huPair, huCtr, huReg, huMem⟩ :=
    store t p (BitVec.ofNat 64 (2 * j)) (BitVec.ofNat 64 (j * 2 ^ 24)) a hp htPc
      ((htReg .x7 (by decide)).trans hState.ptr) ((htReg .x17 (by decide)).trans hState.request)
      ((htReg .x16 (by decide)).trans hState.mask) ((htReg .x15 (by decide)).trans hState.digitMask)
      ((htReg .x14 (by decide)).trans hState.ctr) ((htReg .x13 (by decide)).trans hState.pair)
      ((htReg .x29 (by decide)).trans hState.stride) ((htReg .x28 (by decide)).trans hState.limit)
      ha0 ha1 ha2 ha3
  have hm : MemEqOutside (frame p 1) s u := htMem.append huMem
  have hreg : RegsPreserved clobbers s u :=
    htReg.trans huReg (by intro r hr; simp at hr ⊢; tauto) (fun _ hr => hr)
  have hbranch : ((BitVec.ofNat 64 (2 * (j + 1))).ult 20#64 = true) ↔ j + 1 < 10 := by
    change (decide ((BitVec.ofNat 64 (2 * (j + 1))).toNat < 20) = true) ↔ _
    rw [bv_ofNat_toNat_of_lt (by omega), decide_eq_true_eq]
    omega
  have hpc' : u.pc = (if j + 1 < 10 then 0x15a0#64 else 0x1644#64) := by
    simp only [huPc, counter_next, hbranch]
  have hPtr : u.getReg .x7 = p + 48#64 + 24#64 := by
    rw [BitVec.add_assoc]
    exact huPtr
  refine ⟨26, 26, u, le_rfl, huSteps, hpc', ⟨hu0, hu1⟩, ?_, hreg, hm, rfl⟩
  refine ⟨hPtr, (hreg .x17 (by decide)).trans hState.request,
    (hreg .x12 (by decide)).trans hState.answer, (hreg .x16 (by decide)).trans hState.mask,
    (hreg .x15 (by decide)).trans hState.digitMask, huCtr.trans (counter_next j),
    huPair.trans (pairRegister_next j), (hreg .x29 (by decide)).trans hState.stride,
    (hreg .x28 (by decide)).trans hState.limit, (hreg .x6 (by decide)).trans hState.base,
    (seedMem p 1 hp.1.1 hm _ (by decide)).trans hState.seed0,
    (seedMem p 1 hp.1.1 hm _ (by decide)).trans hState.seed1⟩

private theorem pairAt_frame {s t : MachineState} {p : Word} {a : BitVec 256}
    (h : ∀ i : Fin 6, t.getMem (p + BitVec.ofNat 64 (8 * i.val)) =
      s.getMem (p + BitVec.ofNat 64 (8 * i.val))) (hAt : PairAt s p a) :
    PairAt t p a := by
  have h0 := h 0
  change t.getMem (p + (0 : Word)) = s.getMem (p + (0 : Word)) at h0
  rw [show p + (0 : Word) = p from BitVec.add_zero p] at h0
  have h4 : t.getMem (p + 24#64 + 8#64) = s.getMem (p + 24#64 + 8#64) := by
    rw [BitVec.add_assoc]
    exact h 4
  have h5 : t.getMem (p + 24#64 + 16#64) = s.getMem (p + 24#64 + 16#64) := by
    rw [BitVec.add_assoc]
    exact h 5
  exact ⟨⟨h0.trans hAt.1.1, (h 1).trans hAt.1.2.1, (h 2).trans hAt.1.2.2⟩,
    ⟨(h 3).trans hAt.2.1, h4.trans hAt.2.2.1, h5.trans hAt.2.2.2⟩⟩

private theorem extendFrame (p : Word) (n : Nat) (hNext : (p + 48#64).toNat = p.toNat + 48)
    {s t u : MachineState} (h : MemEqOutside (frame p 1) s t)
    (h' : MemEqOutside (frame (p + 48#64) n) t u) :
    MemEqOutside (frame p (n + 1)) s u := by
  intro w hw
  have hReq := hw (0x1000, 0x1040) (by simp)
  have hAns := hw (0x1180, 0x11a0) (by simp)
  have hArr := hw (p.toNat, p.toNat + 48 * (n + 1)) (by simp)
  have h₁ := h w (by
    intro rng hr
    simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hReq
    · exact hAns
    · simp at hArr ⊢
      omega)
  have h₂ := h' w (by
    intro rng hr
    simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact hReq
    · exact hAns
    · simp only [hNext, Prod.fst, Prod.snd] at hArr ⊢
      omega)
  exact h₂.trans h₁

/-- Store the remaining seed pairs in order. The earlier array slots are
    outside the writes of the recursive suffix. -/
theorem loop (p : Word) (seed : Node) (lf n j : Nat) (s : MachineState)
    (hCount : j + n = 10) (hLow : 0x1320 ≤ p.toNat) (hAlign : p.toNat % 8 = 0)
    (hHigh : p.toNat + 48 * n ≤ MEMORY_BYTES)
    (hpc : s.pc = (if n = 0 then 0x1644#64 else 0x15a0#64))
    (hState : SeedState s p seed lf j) :
    SimRun keygenImage s (KeygenIdeal.seedPairs seed lf n j) (41 * n) (fun t pairs c =>
      t.pc = 0x1644#64 ∧ PairsAt t p pairs ∧ RegsPreserved clobbers s t ∧
      MemEqOutside (frame p n) s t ∧ c = ⟨41 * n, 170 * n, n, n⟩) := by
  induction n generalizing p j s with
  | zero =>
    refine (SimRun.of_steps_val Fin.elim0 (Steps.refl s)).conseq le_rfl ?_
    rintro t a c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hpc, fun i => Fin.elim0 i, RegsPreserved.refl _ _, MemEqOutside.refl _ _, rfl⟩
  | succ n ih =>
    have hp : PairValid p := ⟨⟨hLow, hAlign, by omega⟩, by omega⟩
    have hNext : (p + 48#64).toNat = p.toNat + 48 := by
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      unfold MEMORY_BYTES at hHigh
      omega
    have hstep := pair_step s p seed lf j (by simpa using hpc) hp (by omega) hState
    let prepend (a : BitVec 256) (rest : Fin n → BitVec 256) : Fin (n + 1) → BitVec 256 :=
      Fin.cons a rest
    let tail := fun (a : BitVec 256) => prepend a <$> KeygenIdeal.seedPairs seed lf n (j + 1)
    have hrun := hstep.bind (ideal₂ := tail) (m₂ := 41 * n) (by
      rintro u a c ⟨huPc, _, huState, _, _, _⟩ _
      apply SimRun.map
      exact ih (p + 48#64) (j + 1) u (by omega) (by rw [hNext]; omega)
        (by rw [hNext]; omega) (by rw [hNext]; omega)
        (by rw [huPc]; by_cases hn : n = 0 <;> simp [hn] <;> omega) huState)
    rw [show KeygenIdeal.seedPairs seed lf (n + 1) j =
        (qQuery (reqPrfWotsPair 3 lf j 0 seed) >>= tail) by
      simp only [KeygenIdeal.seedPairs, tail, prepend, map_eq_bind_pure_comp, Function.comp_def]]
    refine hrun.conseq (by omega) ?_
    rintro t pairs c ⟨u, a, c₁, c₂, ⟨_, huAt, _, huReg, huMem, rfl⟩, _,
      ⟨rest, ⟨htPc, htAt, htReg, htMem, rfl⟩, rfl⟩, _, rfl⟩ _
    refine ⟨htPc, ?_, huReg.trans htReg (fun _ h => h) (fun _ h => h),
      extendFrame p n hNext huMem htMem, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp only [prepend, Fin.cons_zero]
        change PairAt t (p + (0 : Word)) a
        rw [show p + (0 : Word) = p from BitVec.add_zero p]
        refine pairAt_frame (fun k => htMem _ ?_) huAt
        intro rng hR
        have hk := k.isLt
        unfold MEMORY_BYTES at hHigh
        simp only [frame, List.mem_cons, List.not_mem_nil, or_false] at hR
        rcases hR with rfl | rfl | rfl <;>
          simp only [hNext, Prod.fst, Prod.snd, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
      · simp only [prepend, Fin.cons_succ, Fin.val_succ]
        have hAddr : p + BitVec.ofNat 64 (48 * (k.val + 1)) =
            p + 48#64 + BitVec.ofNat 64 (48 * k.val) := by
          rw [BitVec.add_assoc, show (48#64 : Word) = BitVec.ofNat 64 48 from rfl, bv_ofNat_add]
          apply congrArg (fun v => p + BitVec.ofNat 64 v)
          omega
        rw [hAddr]
        exact htAt k
    · simp [ExecCost.add, Nat.mul_succ, Nat.add_comm]

end ShrincsGolfCandidate.F139_2846.Machine.KeygenSeedLoop
