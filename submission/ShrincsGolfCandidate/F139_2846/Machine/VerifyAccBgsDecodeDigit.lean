import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeScan

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeDigit

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.OccOwner
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeEntry (digest)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeModel
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeTable
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeScan (ScanInput scan)

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000

def digitAddr (r k : Nat) : Word := digest + BitVec.ofNat 64 (36 + 5 * r + k)

private abbrev beforeStore := verify_block_1d04.take 2
private abbrev afterStore := (verify_block_1d04.drop 3).take 3

shrincs_block digitEnter := symRun {} verify_block_1ccc 0x1ccc#64 5
shrincs_block digitAddress := symRun {} beforeStore 0x1d04#64 3
shrincs_block digitUpdate := symRun {} afterStore 0x1d10#64 4

structure Fields (s : MachineState) (r k sum value : Nat) : Prop where
  row : s.getReg .x20 = BitVec.ofNat 64 (rowAddress (shape r) 0)
  out : s.getReg .x21 = digitAddr r 0
  stride : s.getReg .x10 = 34#64
  width : s.getReg .x19 = BitVec.ofNat 64 (width (shape r))
  index : s.getReg .x31 = BitVec.ofNat 64 k
  sum : s.getReg .x8 = BitVec.ofNat 64 sum
  value : s.getReg .x18 = BitVec.ofNat 64 value

abbrev digitClobbers : List Reg := [.x8, .x18, .x22, .x23, .x24, .x25, .x26, .x31]

private theorem start (s : MachineState) (r k sum value : Nat)
    (hp : s.pc = 0x1ccc#64) (hf : Fields s r k sum value) :
    let t := digitEnter.res.toState s
    Steps verifyImage s 4 7 t ∧ ScanInput t (shape r) k sum 0 value ∧
      RegsPreserved [.x22, .x23, .x24] s t ∧ (∀ a, t.getMem a = s.getMem a) := by
  refine ⟨symRun_sound digitEnter codeAt_verify_block_1ccc s hp trivial, ?_, ?_, fun _ => rfl⟩
  · refine ⟨rfl, ?_, hf.sum, rfl, rfl, hf.value⟩
    change s.getReg .x20 + (s.getReg .x31 * s.getReg .x10) = _
    rw [hf.row, hf.index, hf.stride, ← show BitVec.ofNat 64 34 = 34#64 by rfl,
      ← BitVec.ofNat_mul, bv_ofNat_add]
    unfold rowAddress
    congr 1
    omega
  · intro reg hreg
    cases reg <;> simp at hreg <;> rfl

private theorem addr_ok (r k : Nat) (hr : r < 12) (hk : k < 5) :
    accessValid (digitAddr r k) 1 = true := by
  apply accessValid_of_nat
  · unfold digitAddr
    rw [show digest = BitVec.ofNat 64 0xfdeec8 from rfl, bv_ofNat_add, bv_ofNat_toNat_of_lt (by omega)]
    change 0xfdeec8 + (36 + 5 * r + k) + 1 ≤ 2 ^ 24
    omega
  · omega

private theorem end_digit (s : MachineState) (r k sum digit value : Nat)
    (hp : s.pc = 0x1d04#64) (hr : r < 12) (hk : k < width (shape r))
    (hd : digit ≤ sum) (hs : sum ≤ weight (shape r))
    (hrow : s.getReg .x20 = BitVec.ofNat 64 (rowAddress (shape r) 0))
    (hout : s.getReg .x21 = digitAddr r 0) (hstride : s.getReg .x10 = 34#64)
    (hwidth : s.getReg .x19 = BitVec.ofNat 64 (width (shape r)))
    (hi : s.getReg .x31 = BitVec.ofNat 64 k)
    (hS : s.getReg .x8 = BitVec.ofNat 64 sum)
    (hdigit : s.getReg .x22 = BitVec.ofNat 64 digit)
    (hvalue : s.getReg .x25 = BitVec.ofNat 64 value) :
    ∃ t, Steps verifyImage s 6 6 t ∧
      t.pc = (if k + 1 = width (shape r) then 0x1d1c#64 else 0x1ccc#64) ∧
      Fields t r (k + 1) (sum - digit) value ∧
      RegsPreserved [.x8, .x18, .x31] s t ∧
      (∀ a, t.getMem a = (s.setByte (digitAddr r k) (BitVec.ofNat 8 digit)).getMem a) := by
  let u := digitAddress.res.toState s
  have hw : width (shape r) ≤ 5 := by generalize shape r = x; fin_cases x <;> decide
  have hm : weight (shape r) ≤ 16 := by generalize shape r = x; fin_cases x <;> decide
  have hu : u.getReg .x18 = digitAddr r k := by
    change s.getReg .x21 + s.getReg .x31 = _
    rw [hout, hi]
    unfold digitAddr
    rw [BitVec.add_assoc, bv_ofNat_add]
    rfl
  have hidx : u.getReg .x31 = BitVec.ofNat 64 (k + 1) := by
    change s.getReg .x31 + 1#64 = _
    rw [hi, bv_ofNat_add]
  have hb : (u.getReg .x22).truncate 8 = BitVec.ofNat 8 digit := by
    change (s.getReg .x22).truncate 8 = _
    rw [hdigit]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (show digit < 2 ^ 64 by omega)]
  have hfirst : Steps verifyImage s 2 2 u := symRun_sound digitAddress
    (CodeAt.sub codeAt_verify_block_1d04 0 2 (by decide)) s hp trivial
  have huPC : u.pc = 0x1d0c#64 := rfl
  have hfetch : fetch verifyImage u = some (.base (.SB .x18 .x22 0#12)) := by
    exact (CodeAt.fetch_at codeAt_verify_block_1d04 2 0x01690023#32 (by decide) u huPC).trans rfl
  let v := (u.setByte (digitAddr r k) (BitVec.ofNat 8 digit)).setPC 0x1d10#64
  have hstore : Steps verifyImage u 1 1 v := by
    have ha : u.getReg .x18 + signExtend12 0#12 = digitAddr r k := by
      change u.getReg .x18 + 0#64 = _
      rw [BitVec.add_zero, hu]
    have h := Steps.of_sb hfetch (by rw [ha]; exact addr_ok r k hr (by omega))
    rw [ha, hb] at h
    exact h
  let t := digitUpdate.res.toState v
  have hlast : Steps verifyImage v 3 3 t := symRun_sound digitUpdate
    (CodeAt.sub codeAt_verify_block_1d04 3 3 (by decide)) v rfl trivial
  have hpc : t.pc = (if k + 1 = width (shape r) then 0x1d1c#64 else 0x1ccc#64) := by
    change (if v.getReg .x31 != v.getReg .x19 then 0x1ccc#64 else 0x1d1c#64) = _
    have hv₁ : v.getReg .x31 = u.getReg .x31 := rfl
    have hv₂ : v.getReg .x19 = s.getReg .x19 := rfl
    have hb' : BitVec.ofNat 64 (k + 1) = BitVec.ofNat 64 (width (shape r)) ↔ k + 1 = width (shape r) := by
      constructor
      · intro he
        have hn := congrArg BitVec.toNat he
        rwa [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at hn
      · intro he; rw [he]
    rw [hv₁, hv₂, hidx, hwidth]
    by_cases h : k + 1 = width (shape r) <;> simp [h, hb']
  have hsum : t.getReg .x8 = BitVec.ofNat 64 (sum - digit) := by
    change s.getReg .x8 - s.getReg .x22 = _
    rw [hS, hdigit, bv_ofNat_sub hd (by omega)]
  refine ⟨t, hfirst.trans (hstore.trans hlast), hpc,
    ⟨hrow, hout, hstride, hwidth, hidx, hsum, hvalue⟩, ?_, fun _ => rfl⟩
  intro reg hreg
  cases reg <;> simp at hreg <;> rfl

theorem step (s : MachineState) (r k sum value : Nat)
    (hp : s.pc = 0x1ccc#64) (hf : Fields s r k sum value)
    (hr : r < 12) (hk : k < width (shape r)) (hs : sum ≤ weight (shape r))
    (hv : value < ways (shape r) k sum) (hv' : value < 2353)
    (hdata : RodataAt verifyImage s) :
    let pick := RankedWords.pick (ways (shape r) (k + 1)) (cap (shape r) k) sum value
    ∃ t n, Steps verifyImage s n (n + 3) t ∧ n + 3 = 23 + 10 * pick.1 ∧
      t.pc = (if k + 1 = width (shape r) then 0x1d1c#64 else 0x1ccc#64) ∧
      Fields t r (k + 1) (sum - pick.1) pick.2 ∧ RegsPreserved digitClobbers s t ∧
      (∀ a, t.getMem a = (s.setByte (digitAddr r k) (BitVec.ofNat 8 pick.1)).getMem a) := by
  let sh := shape r
  let fuel := min (cap sh k) sum
  let pick := RankedWords.pick (ways sh (k + 1)) (cap sh k) sum value
  have hw : weight sh ≤ 16 := by generalize sh = x; fin_cases x <;> decide
  have hmass := rank_mass sh k sum hk hs
  let u := digitEnter.res.toState s
  obtain ⟨hstart, hinput, hregs, hmem⟩ := start s r k sum value hp hf
  obtain ⟨v, n, hscan, hn, hregs', hmem', hpc, hval, hdigit⟩ :=
    scan u sh k sum 0 value fuel hinput (RodataAt.of_getMem_eq hdata hmem) hk hs
      (by dsimp [fuel]; omega) hv' (by dsimp [fuel]; rwa [← hmass])
  have hd := (pick_valid sh k sum value hk hs hv).1
  have preserved (reg : Reg) (h₁ : reg ∉ VerifyAccBgsDecodeScan.clobbers)
      (h₂ : reg ∉ ([.x22, .x23, .x24] : List Reg)) :
      v.getReg reg = s.getReg reg := (hregs' reg h₁).trans (hregs reg h₂)
  obtain ⟨t, hstop, hpc', hfields, hregs'', hmem''⟩ :=
    end_digit v r k sum pick.1 pick.2 hpc hr hk hd hs
      ((preserved .x20 (by decide) (by decide)).trans hf.row)
      ((preserved .x21 (by decide) (by decide)).trans hf.out)
      ((preserved .x10 (by decide) (by decide)).trans hf.stride)
      ((preserved .x19 (by decide) (by decide)).trans hf.width)
      ((preserved .x31 (by decide) (by decide)).trans hf.index)
      ((preserved .x8 (by decide) (by decide)).trans hf.sum) hdigit hval
  have hsum : sum ≤ 16 := by exact hs.trans hw
  refine ⟨t, 4 + n + 6, ((hstart.trans hscan).trans hstop).of_eq rfl (by omega),
    by
      change n = 10 * (pick.1 + 1 - 0) at hn
      change 4 + n + 6 + 3 = 23 + 10 * pick.1
      omega,
    hpc', hfields, ?_, ?_⟩
  · intro reg hreg
    refine (hregs'' reg ?_).trans (preserved reg ?_ ?_) <;>
      cases reg <;> simp_all [digitClobbers, VerifyAccBgsDecodeScan.clobbers]
  · intro a
    rw [hmem'']
    have hm (p : Word) : v.mem p = s.mem p := (hmem' p).trans (hmem p)
    simp [MachineState.setByte, MachineState.setMem, MachineState.getMem, hm, pick, sh]

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccBgsDecodeDigit
