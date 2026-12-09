import ShrincsGolfCandidate.S2795.Machine.Dig
import ShrincsGolfCandidate.S2795.Machine.FtsOwnerAll

/-! # Lane S1: `bgs_build_owner` (sign) -/

namespace ShrincsGolfCandidate.S2795.Machine.Specs

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds

set_option maxRecDepth 8000

/-- Tops of a round, 64 bytes per owner. -/
def TopsAt (s : MachineState) (a : Nat) (tops : List (Node × Node)) : Prop :=
  ∀ i < tops.length, NodeAt s (BitVec.ofNat 64 (a + 64 * i)) (tops.getD i 0).1 ∧ NodeAt s (BitVec.ofNat 64 (a + 64 * i + 32)) (tops.getD i 0).2
/-- Bytes per owner in the output of round `r`. -/
def topStep (r : Nat) : Nat := if r = 0 then 32 else 64
/-- Slots that the opened owner of round `r` writes. -/
def edgeRange (r : Nat) : List (Nat × Nat) :=
  [(slotA (1 + ftsEdgeOff r), slotA (1 + ftsEdgeOff r + roundL r)), if r = 14 then (slotA 0, slotA 1) else (0, 0)]

/-- `bgs_build_owner`: owner `ow` of round `r`; with `act` it also saves what the target opens. -/
theorem buildOwner_spec (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner) (seed : BitVec 128) (gd : GoodDigest) (r ow src dst : Nat)
    (tops : List (Node × Node)) (act : Bool) (hr : r < 15) (how : ow < nOwners gd.pos.U r) (hro : RodataAt s) (hgd : DigestInMem s gd)
    (hseed : SkSeedInMem s seed) (hds : FDigs s r (gd.ch.digits r)) (hbuf : src = 0xa0000 ∧ dst = 0xa8000 ∨ src = 0xa8000 ∧ dst = 0xa0000)
    (htops : r = 14 ∨ tops.length = nOwners gd.pos.U (r + 1) ∧ TopsAt s src tops) (hsp : StackOK s 144) (hhi : (s.getReg .x2).toNat ≤ RODATA_LO)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 r) (ha1 : s.getReg .x11 = BitVec.ofNat 64 ow) (ha2 : s.getReg .x12 = BitVec.ofNat 64 src)
    (ha3 : s.getReg .x13 = if act then BitVec.ofNat 64 (gd.ch.leaf r) else -1) (ha4 : s.getReg .x14 = BitVec.ofNat 64 (dst + topStep r * ow)) :
    SimRun signImage s (ftsOwnerM seed gd.pos.nat r tops (gd.ch.leaf r) (gd.ch.digits r) ow) 13000 (fun t o c =>
      Ret s t callerClob ([(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (dst + topStep r * ow, dst + topStep r * (ow + 1)), stk s 144] ++
        if act then edgeRange r else []) ∧
      NodeAt t (BitVec.ofNat 64 (dst + topStep r * ow)) o.1.1 ∧ (r ≠ 0 → NodeAt t (BitVec.ofNat 64 (dst + 64 * ow + 32)) o.1.2) ∧
      (act → (r = 14 → NodeAt t (BitVec.ofNat 64 (slotA 0)) o.2.1) ∧
        ∀ d < roundL r, NodeAt t (BitVec.ofNat 64 (slotA (1 + ftsEdgeOff r + d))) (o.2.2.getD d 0)) ∧
      Cost c 12000 260) := by
  have hr2 : RODATA_LO = 0xfffb20 := rfl
  obtain ⟨hs8, hs0, -⟩ := hsp
  have hU : gd.pos.U ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) (by unfold HTPos.uLog HTPos.sh shallow; split_ifs <;> decide)
  have hU0 : 1 ≤ gd.pos.U := Nat.one_le_two_pow
  have hn : nOwners gd.pos.U r ≤ 512 ∧ (r = 0 → nOwners gd.pos.U r ≤ 64) := by unfold nOwners; split_ifs <;> omega
  have hw : r < 15 → ∀ d, (gd.ch.digits r).getD d 0 ≤ cap r d := fun hr d => by
    rw [Choice.digits, dif_pos hr]
    have hk : (gd.ch.wd ⟨r, hr⟩).val < (words r).length := by rw [words_length r hr]; exact (gd.ch.wd ⟨r, hr⟩).isLt
    obtain ⟨_, _, h⟩ := words_spec r hr (digitsOf r (gd.ch.wd ⟨r, hr⟩).val) (by rw [digitsOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact List.getElem_mem hk)
    by_cases hd : d < (digitsOf r (gd.ch.wd ⟨r, hr⟩).val).length
    · exact h d hd
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact Nat.zero_le _
  have hst : topStep r = FtsOwn.ownLen r := rfl
  have hstep : topStep r = if r = 0 then 32 else 64 := rfl
  have hd1 : topStep r * ow + topStep r ≤ 0x8000 ∧ topStep r * ow % 8 = 0 := by rw [hstep]; split_ifs <;> omega
  obtain ⟨F, hF⟩ : ∃ F, (s.getReg .x2).toNat = F + 144 := ⟨(s.getReg .x2).toNat - 144, by omega⟩
  have h2 : s.getReg .x2 = BitVec.ofNat 64 (F + 144) := by rw [← hF]; simp
  let o : FtsOwn.Own := ⟨r, ow, gd.pos.nat, F, dst + topStep r * ow, gd.ch.leaf r, act, gd.ch.digits r⟩
  have ok : o.Ok := {
    r := hr, F8 := by change F % 8 = 0; omega, F0 := by change _ ≤ F; omega, F1 := by change F + 144 ≤ _; omega
    d8 := by change (dst + _) % 8 = 0; omega, d0 := by change _ ≤ dst + _; omega, d1 := by change dst + _ + topStep r ≤ _; omega
    lf := by change gd.ch.leaf r < 2 ^ roundL r; rw [Choice.leaf, dif_pos hr]; exact (gd.ch.lf ⟨r, hr⟩).isLt, ds := hw hr }
  have hrun := FtsOwn.owner_run (o := o) (src := src) (tops := tops) (seed := seed) ok hpc (lt_of_lt_of_le how hn.1) (lt_trans gd.pos.nat_lt (by decide)) h2 ha0 ha1 ha2 ha3 ha4
    hgd.pos (by have h := hgd.uLog; rw [show ADDR_UINIT + 8#64 = 0x1118#64 by decide] at h; rw [h, HTPos.uLog, posSh_nat]) (by have h := hro (84 + r) (by omega); rw [show RODATA_LO + 8 * (84 + r) = 0xfffdc0 + 8 * r by omega] at h; exact h)
    (fun d hd => by have h := hds d hd; rw [bv_ofNat_add] at h; exact h) hseed (by omega) (by omega) (by omega) (by change dst + _ + topStep r ≤ _ ∨ _ ≤ dst + _; omega) (by
      intro hr14 x hx
      change r ≠ 14 at hr14; change x < 2 ^ roundL r at hx
      obtain ⟨hl, ht⟩ := htops.resolve_left hr14
      have hc : child r ow x < tops.length := by
        rw [hl, nOwners, if_neg (by omega)]
        have h5 : child r ow x < 512 := Nat.mod_lt _ (by decide)
        split_ifs with h
        · obtain rfl : r = 0 := by omega
          rw [nOwners, if_pos rfl] at how
          have hx : x < 16 := hx
          have h6 : child 0 ow x ≤ ow * 16 + x := Nat.mod_le _ _
          omega
        · exact h5
      exact ⟨FtsOwn.nd_iff.mp (ht _ hc).1, FtsOwn.nd_iff.mp (ht _ hc).2⟩)
  refine SimRun.conseq hrun (by decide) ?_
  rintro t x c ⟨h, hcy, hbl⟩ _
  refine ⟨⟨h.pc, h.regs, h.mem.mono fun a ha => ?_⟩, FtsOwn.nd_iff.mpr h.left, fun h0 => ?_, fun ha => ⟨fun h14 => FtsOwn.nd_iff.mpr (h.guard ha h14), fun d hd => FtsOwn.nd_iff.mpr (h.eds ha d hd)⟩, hcy, hbl⟩
  · have hE : FtsOwn.ownW o = [(0x1000, 0x1060), (0x4500, 0x4540), (0x5c200, 0x5c600), (dst + topStep r * ow, dst + topStep r * (ow + 1)), stk s 144] ++
        if act then edgeRange r else [] := by
      have e1 : stk s 144 = (F, F + 144) := by rw [stk, hF, Nat.add_sub_cancel]
      have e2 : dst + topStep r * (ow + 1) = dst + topStep r * ow + FtsOwn.ownLen r := by rw [Nat.mul_succ, hst, Nat.add_assoc]
      have e3 : slotA (1 + ftsEdgeOff r + roundL r) = slotA (1 + ftsEdgeOff r + 0) + 32 * roundL r := by unfold slotA; omega
      rw [e1, e2, edgeRange, e3]; rfl
    rw [hE]; exact ha
  · have h := h.right h0
    rw [FtsOwn.nd_iff]
    have e : dst + 64 * ow + 32 = o.dst + 32 := by change _ = dst + topStep r * ow + 32; rw [hstep, if_neg h0]
    rw [e]; exact h

end ShrincsGolfCandidate.S2795.Machine.Specs
