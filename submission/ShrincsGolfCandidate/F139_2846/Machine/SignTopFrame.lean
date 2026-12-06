import ShrincsGolfCandidate.F139_2846.Machine.SignTargets

namespace ShrincsGolfCandidate.F139_2846.Machine.SignTopFrame

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Requests
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

set_option maxRecDepth 8000

def savedReg : Fin 8 → Reg := ![.x22, .x21, .x20, .x19, .x18, .x9, .x8, .x1]

def SavedAt (s : MachineState) (p : Word) (caller : MachineState) : Prop :=
  ∀ j : Fin 8, s.getMem (p + BitVec.ofNat 64 (8 * j.val)) = caller.getReg (savedReg j)

def StackValid (p : Word) : Prop :=
  0x6000 ≤ p.toNat ∧ p.toNat % 8 = 0 ∧ p.toNat + 64 ≤ MEMORY_BYTES

theorem stackAddress {p : Word} (hv : StackValid p) {n : Nat} (hn : n < 64) :
    (p + BitVec.ofNat 64 n).toNat = p.toNat + n := by
  have hh := hv.2.2
  unfold MEMORY_BYTES at hh
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem stackAccess {p : Word} (hv : StackValid p) (j : Fin 8) :
    accessValid (p + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  have hj := j.isLt
  have ha := hv.2.1
  have hh := hv.2.2
  apply accessValid_of_nat <;> rw [stackAddress hv (by omega)] <;> omega

shrincs_block enterBlock := symRun {} sign_block_15a8 sign_pc_xmss_tree 13

private theorem enterObligs (s : MachineState) (p : Word) (hv : StackValid p)
    (hs : s.getReg .x2 = p + 64#64) : enterBlock.res.obligs s := by
  have h0 := stackAccess hv 0
  have h1 := stackAccess hv 1
  have h2 := stackAccess hv 2
  have h3 := stackAccess hv 3
  have h4 := stackAccess hv 4
  have h5 := stackAccess hv 5
  have h6 := stackAccess hv 6
  have h7 := stackAccess hv 7
  change accessValid (p + 0#64) 8 = true at h0
  rw [BitVec.add_zero] at h0
  change accessValid (p + 8#64) 8 = true at h1
  change accessValid (p + 16#64) 8 = true at h2
  change accessValid (p + 24#64) 8 = true at h3
  change accessValid (p + 32#64) 8 = true at h4
  change accessValid (p + 40#64) 8 = true at h5
  change accessValid (p + 48#64) 8 = true at h6
  change accessValid (p + 56#64) 8 = true at h7
  simp (config := {decide := true}) [Result.obligs, enterBlock.res, Oblig.all, Oblig.holds, Addr.eval,
    E.eval, hs, BitVec.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7]

/-- Allocate the recursive tree frame and retain the heap index and first leaf. -/
theorem enter (s : MachineState) (p h : Word) (hv : StackValid p)
    (hs : s.getReg .x2 = p + 64#64) (hp : s.pc = sign_pc_xmss_tree)
    (hh : s.getReg .x10 = h) :
    ∃ t, Steps signImage s 12 12 t ∧ t.pc = (if h = 0 then 0x1684#64 else 0x15d8#64) ∧
      t.getReg .x2 = p ∧ t.getReg .x8 = s.getReg .x11 ∧ t.getReg .x9 = s.getReg .x12 ∧
      SavedAt t p s ∧ RegsPreserved [.x2, .x8, .x9] s t ∧
      MemEqOutside [(p.toNat, p.toNat + 64)] s t := by
  let t := enterBlock.res.toState s
  have hAdd (x y : Word) : p + x = p + y ↔ x = y :=
    ⟨word_add_cancel_left, congrArg (p + ·)⟩
  refine ⟨t, symRun_sound enterBlock codeAt_sign_block_15a8 s hp (enterObligs s p hv hs),
    ?_, ?_, rfl, rfl, ?_, SymState.regsPreserved (st := enterBlock.res.st) rfl s _, ?_⟩
  · simp [t, enterBlock.res, E.eval, CmpOp.eval, hh]
  · change s.getReg .x2 + (-64#64) = p
    rw [hs, BitVec.add_assoc]
    exact BitVec.add_zero p
  · intro j
    fin_cases j <;> simp (config := {decide := true}) [t, enterBlock.res, memEval, Addr.eval,
      E.eval, savedReg, hs, BitVec.add_assoc, hAdd]
  · apply SymState.memEqOutside
    intro kv hk a ha he
    have hout := ha (p.toNat, p.toNat + 64) (by simp)
    rw [he] at hout
    have hlim := hv.2.2
    unfold MEMORY_BYTES at hlim
    simp only [enterBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Addr.eval, E.eval, hs, BitVec.add_assoc,
        BitVec.toNat_add, BitVec.toNat_ofNat] at hout <;> omega

abbrev cacheAddr (i : Nat) : Word := BitVec.ofNat 64 (0x4000 + 16 * i)

abbrev cacheRange (i : Nat) : Nat × Nat := (0x4000 + 16 * i, 0x4010 + 16 * i)

private theorem storeBase (i : Nat) (hi : i < 512) :
    ((BitVec.ofNat 64 i <<< 32) >>> 28) + 0x4000#64 = cacheAddr i := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt (by omega : i * 2 ^ 32 < 2 ^ 64)]
  rw [show i * 2 ^ 32 / 2 ^ 28 = i * 16 by omega]
  omega

private theorem cacheAccess (i : Nat) (hi : i < 512) (n : Nat) (hn : n = 0 ∨ n = 8) :
    accessValid (cacheAddr i + BitVec.ofNat 64 n) 8 = true := by
  apply accessValid_of_nat <;>
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, MEMORY_BYTES] <;> omega

private def restoreCode := sign_block_16ac.drop 6

private theorem restoreAt : CodeAt signImage 0x16c4#64 restoreCode :=
  sign_codeAt_slice 433 10 (by rw [signCode_length]; decide)

shrincs_block storeBlock := symRun {} sign_block_16ac 0x16ac#64 6
shrincs_block restoreBlock := symRun {} restoreCode 0x16c4#64 9

private theorem restoreObligs (s : MachineState) (p : Word) (hv : StackValid p)
    (hs : s.getReg .x2 = p) : restoreBlock.res.obligs s := by
  have h0 := stackAccess hv 0
  have h1 := stackAccess hv 1
  have h2 := stackAccess hv 2
  have h3 := stackAccess hv 3
  have h4 := stackAccess hv 4
  have h5 := stackAccess hv 5
  have h6 := stackAccess hv 6
  have h7 := stackAccess hv 7
  change accessValid (p + 0#64) 8 = true at h0
  rw [BitVec.add_zero] at h0
  change accessValid (p + 8#64) 8 = true at h1
  change accessValid (p + 16#64) 8 = true at h2
  change accessValid (p + 24#64) 8 = true at h3
  change accessValid (p + 32#64) 8 = true at h4
  change accessValid (p + 40#64) 8 = true at h5
  change accessValid (p + 48#64) 8 = true at h6
  change accessValid (p + 56#64) 8 = true at h7
  simp [Result.obligs, restoreBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs,
    h0, h1, h2, h3, h4, h5, h6, h7]

abbrev restored : List Reg := [.x1, .x2, .x8, .x9, .x18, .x19, .x20, .x21, .x22]

/-- Store the returned node at its heap index, restore the frame, and return. -/
theorem finish (s caller : MachineState) (p : Word) (i : Nat) (node : NodeM)
    (hi : i < 512) (hv : StackValid p) (hp : s.pc = 0x16ac#64)
    (hs : s.getReg .x2 = p) (hx : s.getReg .x8 = BitVec.ofNat 64 i) (hm : SavedAt s p caller)
    (hl : s.getReg .x10 = (packNodeM node).1) (hh : s.getReg .x11 = (packNodeM node).2) :
    ∃ t, Steps signImage s 16 16 t ∧ t.pc = (caller.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x2 = p + 64#64 ∧ SignTargets.NodeAt t i node ∧
      t.getReg .x10 = (packNodeM node).1 ∧ t.getReg .x11 = (packNodeM node).2 ∧
      (∀ j : Fin 8, t.getReg (savedReg j) = caller.getReg (savedReg j)) ∧
      RegsPreserved (.x12 :: restored) s t ∧ MemEqOutside [cacheRange i] s t := by
  let v := storeBlock.res.toState s
  have hbase : ((s.getReg .x8 <<< 32) >>> 28) + 0x4000#64 = cacheAddr i := by
    rw [hx]
    exact storeBase i hi
  have hbase8 : ((s.getReg .x8 <<< 32) >>> 28) + 0x4008#64 = cacheAddr i + 8#64 := by
    rw [← hbase, BitVec.add_assoc]
    rfl
  have hplus : cacheAddr i + 8#64 = BitVec.ofNat 64 (0x4008 + 16 * i) := by
    rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    congr 1
    omega
  have hne : cacheAddr i ≠ cacheAddr i + 8#64 := by
    intro he
    have h := word_add_cancel_left ((BitVec.add_zero (cacheAddr i)).trans he)
    exact (by decide : (0#64 : Word) ≠ 8#64) h
  have ho : storeBlock.res.obligs s := by
    have hi0 := cacheAccess i hi 0 (Or.inl rfl)
    have hi1 := cacheAccess i hi 8 (Or.inr rfl)
    change accessValid (cacheAddr i + 0#64) 8 = true at hi0
    rw [BitVec.add_zero] at hi0
    change accessValid (cacheAddr i + 8#64) 8 = true at hi1
    simp [Result.obligs, storeBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
      BinOp.eval, hbase, hbase8, hi0, hi1]
  have hstore : Steps signImage s 6 6 v := symRun_sound storeBlock codeAt_sign_block_16ac s hp ho
  have hframe : MemEqOutside [cacheRange i] s v := by
    apply SymState.memEqOutside
    intro kv hk a ha he
    have hout := ha (cacheRange i) (by simp)
    simp only [storeBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · change a = ((s.getReg .x8 <<< 32) >>> 28) + 0x4008#64 at he
      rw [he, hbase8] at hout
      simp only [cacheRange, BitVec.toNat_add, BitVec.toNat_ofNat] at hout
      omega
    · change a = ((s.getReg .x8 <<< 32) >>> 28) + 0x4000#64 at he
      rw [he, hbase] at hout
      simp only [cacheRange, BitVec.toNat_ofNat] at hout
      omega
  have hvs : SavedAt v p caller := by
    intro j
    rw [hframe, hm j]
    intro r hr
    rcases List.mem_singleton.mp hr with rfl
    right
    have hj := j.isLt
    rw [stackAddress hv (by omega)]
    have := hv.1
    change 0x4010 + 16 * i ≤ _
    omega
  let u := restoreBlock.res.toState v
  have hrest : Steps signImage v 9 9 u :=
    symRun_sound restoreBlock restoreAt v rfl (restoreObligs v p hv hs)
  let t := u.setPC (u.getReg .x1 &&& ~~~1#64)
  have hret : Steps signImage u 1 1 t := Steps.of_ret restoreAt 9 rfl u rfl
  have hsave (j : Fin 8) : u.getReg (savedReg j) = caller.getReg (savedReg j) := by
    fin_cases j <;> first
      | (change v.getMem (s.getReg .x2) = _; rw [hs]
         have h := hvs 0
         change v.getMem (p + 0#64) = caller.getReg .x22 at h
         rwa [BitVec.add_zero] at h)
      | (change v.getMem (s.getReg .x2 + 8#64) = _; rw [hs]; exact hvs 1)
      | (change v.getMem (s.getReg .x2 + 16#64) = _; rw [hs]; exact hvs 2)
      | (change v.getMem (s.getReg .x2 + 24#64) = _; rw [hs]; exact hvs 3)
      | (change v.getMem (s.getReg .x2 + 32#64) = _; rw [hs]; exact hvs 4)
      | (change v.getMem (s.getReg .x2 + 40#64) = _; rw [hs]; exact hvs 5)
      | (change v.getMem (s.getReg .x2 + 48#64) = _; rw [hs]; exact hvs 6)
      | (change v.getMem (s.getReg .x2 + 56#64) = _; rw [hs]; exact hvs 7)
  refine ⟨t, hstore.trans (hrest.trans hret), ?_, ?_, ?_, hl, hh, hsave, ?_, hframe⟩
  · change u.getReg .x1 &&& ~~~1#64 = _
    rw [show u.getReg .x1 = caller.getReg .x1 from hsave 7]
  · change s.getReg .x2 + 64#64 = _
    rw [hs]
  · constructor
    · change v.getMem (cacheAddr i) = _
      simpa (config := {decide := true}) [v, storeBlock.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hbase, hbase8, hne] using hl
    · change v.getMem (BitVec.ofNat 64 (0x4008 + 16 * i)) = _
      rw [← hplus]
      simpa (config := {decide := true}) [v, storeBlock.res, memEval, Addr.eval, E.eval,
        BinOp.eval, hbase8] using hh
  · have hreg₁ : RegsPreserved [.x8, .x12] s v :=
      SymState.regsPreserved (st := storeBlock.res.st) rfl s _
    have hreg₂ : RegsPreserved restored v u :=
      SymState.regsPreserved (st := restoreBlock.res.st) rfl v _
    intro r hr
    rw [MachineState.getReg_setPC, hreg₂ r (by simp_all), hreg₁ r (by simp_all [restored])]

end ShrincsGolfCandidate.F139_2846.Machine.SignTopFrame
