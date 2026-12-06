import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeFields

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.BgsCode
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeEntry
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeModel
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeRoundHead
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeRound
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeFields
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeDigit

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

structure Cursor (s : MachineState) (w0 w1 w2 w3 : Word) (r : Fin 12) : Prop where
  regs : RoundRegs s r
  owner : s.getReg .x29 = BitVec.ofNat 64 (bgsOwner (decodeHMsgWords w0 w1 w2 w3) r).addr
  edges : s.getReg .x11 = w1
  limit : s.getReg .x16 = 12#64
  ranks : ∀ i : Fin 12, rankAt s i.val = BitVec.ofNat 32 (rank w2.toNat w3.toNat i.val)
  rodata : RodataAt verifyImage s

private theorem next_regs (s t : MachineState) (r j : Fin 12)
    (hi : RoundRegs s r) (hp : t.getReg .x12 = BitVec.ofNat 64 j.val)
    (h : RegsPreserved roundClobbers s t) : RoundRegs t j :=
  ⟨hp, (h .x13 (by decide)).trans hi.leaves, (h .x14 (by decide)).trans hi.owners,
    (h .x15 (by decide)).trans hi.digits, (h .x17 (by decide)).trans hi.weights,
    (h .x5 (by decide)).trans hi.ranks, (h .x6 (by decide)).trans hi.last,
    (h .x7 (by decide)).trans hi.shapeStride, (h .x28 (by decide)).trans hi.ways,
    (h .x10 (by decide)).trans hi.countStride, (h .x30 (by decide)).trans hi.guardedRound⟩

private theorem next_rank {s t : MachineState} (h : MemEqOutside outputFrame s t) (r : Fin 12) :
    rankAt t r.val = rankAt s r.val := by
  unfold rankAt
  rw [h]
  intro rg hrg
  simp only [outputFrame, List.mem_singleton] at hrg
  subst rg
  fin_cases r <;> decide

private theorem next_data {s t : MachineState} (h : MemEqOutside outputFrame s t)
    (hdata : RodataAt verifyImage s) : RodataAt verifyImage t := by
  intro i hi
  rw [← hdata i hi, dataBase_verify]
  apply h.getByte (by simp [outputFrame])
  intro rg hrg
  simp only [outputFrame, List.mem_singleton] at hrg
  subst rg
  right
  have hi' : i < 135271 := by simpa only [verifyImage, verifyRodataBytes_length] using hi
  change 0xfdef28 ≤ (BitVec.ofNat 64 (0xfdef90 + i)).toNat
  rw [bv_ofNat_toNat_of_lt (by omega)]
  omega

private theorem truncate_byte (v : Word) : v.truncate 8 = BitVec.ofNat 8 v.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem rounds (s : MachineState) (w0 w1 w2 w3 : Word) (start remaining : Nat)
    (hlen : start + remaining = 12)
    (hpc : s.pc = if remaining = 0 then 0x1d30#64 else 0x1c2c#64)
    (hready : ∀ h : start < 12, Cursor s w0 w1 w2 w3 ⟨start, h⟩) :
    ∃ t n c, Steps verifyImage s n c t ∧ c ≤ 325 * remaining ∧ t.pc = 0x1d30#64 ∧
      RegsPreserved roundClobbers s t ∧ MemEqOutside outputFrame s t ∧
      (∀ r : Fin 12, start ≤ r.val → RowAt t (decodeHMsgWords w0 w1 w2 w3) r) ∧
      (∀ a, (∀ r : Fin 12, start ≤ r.val → OutsideRow a r) → t.getByte a = s.getByte a) := by
  induction remaining generalizing s start with
  | zero =>
    exact ⟨s, 0, 0, Steps.refl s, le_rfl, hpc, RegsPreserved.refl roundClobbers s,
      MemEqOutside.refl outputFrame s, fun r hr => by have := r.isLt; omega, fun _ _ => rfl⟩
  | succ rem ih =>
    let r : Fin 12 := ⟨start, by omega⟩
    let d := decodeHMsgWords w0 w1 w2 w3
    have hr := hready r.isLt
    obtain ⟨u, n, c, hs, hc, hp, hround, howner, hregs, hm, how, hleaf, hdigit, hb⟩ :=
      VerifyAccBgsDecodeRound.run s r w1 w2 w3 (bgsOwner d r).addr (by simpa using hpc)
        hr.regs hr.limit hr.edges hr.owner (hr.ranks r) hr.rodata
    have hnext : u.pc = if rem = 0 then 0x1d30#64 else 0x1c2c#64 := by
      change u.pc = _ at hp
      have he : r.val + 1 = 12 ↔ rem = 0 := by change start + 1 = 12 ↔ rem = 0; omega
      simpa only [he] using hp
    have hready' (h : start + 1 < 12) : Cursor u w0 w1 w2 w3 ⟨start + 1, h⟩ := by
      have he : start < 11 := by omega
      refine ⟨next_regs s u r _ hr.regs hround hregs, ?_,
        (hregs .x11 (by decide)).trans hr.edges, (hregs .x16 (by decide)).trans hr.limit,
        fun j => (next_rank hm j).trans (hr.ranks j), next_data hm hr.rodata⟩
      exact howner.trans (owner_decode w0 w1 w2 w3 ⟨start, he⟩)
    obtain ⟨t, m, c', ht, hc', hp', hr', hm', hrows, hpreserve⟩ :=
      ih u (start + 1) (by omega) hnext hready'
    refine ⟨t, n + m, c + c', hs.trans ht, by omega, hp',
      fun reg hx => (hr' reg hx).trans (hregs reg hx), hm.trans hm', ?_, ?_⟩
    · intro j hj
      by_cases he : j.val = start
      · have he' : j = r := Fin.ext he
        subst j
        refine ⟨?_, ?_, ?_⟩
        · rw [hpreserve _ (fun j hj => outside_owner j r (by
            intro eq; have h := congrArg Fin.val eq; change r.val = j.val at h; dsimp [r] at h; omega))]
          exact how
        · rw [hpreserve _ (fun j hj => outside_leaf j r (by
            intro eq; have h := congrArg Fin.val eq; change r.val = j.val at h; dsimp [r] at h; omega)),
            hleaf, truncate_byte, leaf_decode w0 w1 w2 w3 r]
        · intro k hk
          rw [hpreserve _ (fun j hj => outside_digit j r (by
            intro eq; have h := congrArg Fin.val eq; change r.val = j.val at h; dsimp [r] at h; omega) k hk),
            hdigit k hk, digits_decode w0 w1 w2 w3 r]
      · exact hrows j (by omega)
    · intro a ha
      have ha' := ha r (by exact le_rfl)
      exact (hpreserve a (fun j hj => ha j (by omega))).trans (hb a ha'.1 ha'.2.1 ha'.2.2)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeLoop
