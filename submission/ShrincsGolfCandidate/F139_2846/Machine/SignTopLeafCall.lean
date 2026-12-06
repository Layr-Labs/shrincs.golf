import ShrincsGolfCandidate.F139_2846.Machine.SignStart

namespace ShrincsGolfCandidate.F139_2846.Machine.SignTopLeafCall

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base

set_option maxRecDepth 8000

private def init : SymState := { SymState.init with regs := RegFile.init.set .x10 (.c 0#64) }

shrincs_block enterBlock := pathRun {} signImage sign_pc_wots_leaf 64 sign_pc_xmss_tree init

private theorem init_eq (s : MachineState) (hp : s.pc = sign_pc_xmss_tree)
    (hz : s.getReg .x10 = 0#64) : init.toState s sign_pc_xmss_tree = s := by
  refine MachineState.ext' ?_ rfl rfl hp.symm rfl rfl rfl rfl
  funext r
  cases r <;> first | rfl | exact hz.symm

private theorem slot_nat (sp : Word) (n : Nat) (hs : n ≤ sp.toNat) :
    (sp + -BitVec.ofNat 64 n).toNat = sp.toNat - n := by
  have hsp : BitVec.ofNat 64 sp.toNat = sp := by simp
  calc
    (sp + -BitVec.ofNat 64 n).toNat = (BitVec.ofNat 64 sp.toNat - BitVec.ofNat 64 n).toNat := by
      rw [hsp, BitVec.sub_eq_add_neg]
    _ = sp.toNat - n := by
      rw [bv_ofNat_sub hs sp.isLt, bv_ofNat_toNat_of_lt (by have := sp.isLt; omega)]

structure AtLeaf (t : MachineState) (sp first : Word) : Prop where
  pc : t.pc = sign_pc_wots_leaf
  stack : t.getReg .x2 = sp - 64#64
  layer : t.getReg .x10 = 3#64
  index : t.getReg .x11 = first
  tree : t.getReg .x12 = 0#64
  length : t.getReg .x13 = 20#64
  last : t.getReg .x14 = 69#64
  digits : t.getReg .x15 = 0#64
  signature : t.getReg .x16 = 0#64
  prefixOnly : t.getReg .x17 = 0#64
  returnAddr : t.getReg .x1 = 0x16ac#64

/-- At height zero the up-front XMSS routine calls the full WOTS leaf
    with no signing digits. -/
theorem enter (s : MachineState) (sp first : Word)
    (hp : s.pc = sign_pc_xmss_tree) (hz : s.getReg .x10 = 0#64)
    (hs : s.getReg .x2 = sp) (hf : s.getReg .x12 = first) (hlo : 64 ≤ sp.toNat)
    (ha : sp.toNat % 8 = 0) (hhi : sp.toNat ≤ MEMORY_BYTES) :
    ∃ t, Steps signImage s 22 22 t ∧ AtLeaf t sp first := by
  have hv (n : Nat) (hn : 8 ≤ n ∧ n ≤ 64 ∧ n % 8 = 0) :
      accessValid (sp + -BitVec.ofNat 64 n) 8 = true := by
    apply accessValid_of_nat
    · rw [slot_nat sp n (by omega)]; omega
    · rw [slot_nat sp n (by omega)]; omega
  have ho : ∀ o ∈ enterBlock.res.st.obl, o.holds s := by
    intro o ho
    simp only [enterBlock.res, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change accessValid (s.getReg .x2 + -(64#64)) 8 = true
      rw [hs]
      exact hv 64 (by decide)
    · change accessValid (s.getReg .x2 + -(56#64)) 8 = true
      rw [hs]
      exact hv 56 (by decide)
    · change accessValid (s.getReg .x2 + -(48#64)) 8 = true
      rw [hs]
      exact hv 48 (by decide)
    · change accessValid (s.getReg .x2 + -(40#64)) 8 = true
      rw [hs]
      exact hv 40 (by decide)
    · change accessValid (s.getReg .x2 + -(32#64)) 8 = true
      rw [hs]
      exact hv 32 (by decide)
    · change accessValid (s.getReg .x2 + -(24#64)) 8 = true
      rw [hs]
      exact hv 24 (by decide)
    · change accessValid (s.getReg .x2 + -(16#64)) 8 = true
      rw [hs]
      exact hv 16 (by decide)
    · change accessValid (s.getReg .x2 + -(8#64)) 8 = true
      rw [hs]
      exact hv 8 (by decide)
  obtain ⟨hst, _, _⟩ := pathRun_sound {} signImage sign_pc_wots_leaf s 64 sign_pc_xmss_tree
    init _ enterBlock ho
  rw [init_eq s hp hz] at hst
  let t := enterBlock.res.toState s
  refine ⟨t, hst, ⟨rfl, ?_, rfl, hf, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  change s.getReg .x2 + (-64#64) = _
  rw [hs, BitVec.sub_eq_add_neg]

end ShrincsGolfCandidate.F139_2846.Machine.SignTopLeafCall
