import ShrincsGolf.Riscv
import ShrincsGolfCandidate.Bgs4.Codebook
import ShrincsGolfCandidate.Bgs4.D180V9Data

/-!
# V9 run/skip select table: machine-exact model and kernel check

`v9SelectCode` (35 words, `Machine/Images.lean`) decodes `d180Sel k` from `d180V9Data`. The caller
leaves `t2 = sp + 4 * (k / 512)`, `t3` = the anchor's bit position and `t6 = k`. The routine loads the
anchor rank, keeps `j = k % 512` in `t6` and walks pairs `(run, skip)` from the anchor:

* `PEEK` assembles a 64-bit window of the bitstream at bit `t3` and takes its top two bits as the run
  field `f`; a zero field stands for three entries (`t6 -= 3`) and narrows the next skip field to two bits.
* `RUN` subtracts `f` from `t6`; when `t6` turns negative the rank in `t2` is the answer (`DONE`).
* `TOP` reads the skip field (three bits, or two after a zero field); a zero field escapes to `EZ`,
  which counts leading zeros and reads a longer field. `SKIPF` adds the skip to `t2`.

The model below follows the instructions exactly (64-bit words, shift amounts mod 64, one cycle per
instruction), so the machine proof in `Machine/V9Select.lean` is a block-by-block simulation of it.
`v9Check` runs one pass per anchor block in the kernel and checks every entry against `d180SelN`
together with the cycle bound `v9MaxWalkCycles`.
-/

namespace ShrincsGolfCandidate.Bgs4

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Codebook

/-- Little-endian 32-bit word `w` of the table. -/
def v9Word (w : Nat) : Nat := (d180V9Packed >>> (32 * w)) % 2 ^ 32

/-- Little-endian 16-bit halfword at byte `i` of the table. -/
def v9Half (i : Nat) : Nat := (d180V9Packed >>> (8 * i)) % 2 ^ 16

/-- The 64-bit window `PEEK` assembles at bit position `p`. -/
def v9Win (p : Word) : Word :=
  ((BitVec.ofNat 64 (v9Word (p.toNat / 32)) <<< 32) ||| BitVec.ofNat 64 (v9Word (p.toNat / 32 + 1)))
    <<< ((p &&& 31#64).toNat % 64)

/-- State at `RUN` after the field loop. -/
structure V9Peek where
  /-- `t3` -/
  pos : Word
  /-- `a0`: the window of the nonzero field -/
  win : Word
  /-- `a2`: the nonzero run field -/
  field : Word
  /-- `a4`: width of the skip field that follows -/
  width : Word
  /-- zero fields passed (three entries each) -/
  zeros : Nat
  /-- cycles from `PEEK` to `RUN` -/
  cost : Nat
  deriving DecidableEq

/-- The field loop from `PEEK` (`t3 = p`, `a4 = a`) to `RUN`. -/
def v9Peek : Nat → Word → Word → Option V9Peek
  | 0, _, _ => none
  | fuel + 1, p, a =>
      if p.toNat < 12192 then
        if v9Win p >>> 62 = 0#64 then
          (v9Peek fuel (p + 2#64) 2#64).map fun r => { r with zeros := r.zeros + 1, cost := 15 + r.cost }
        else some ⟨p + 2#64, v9Win p, v9Win p >>> 62, a, 0, 12⟩
      else none

/-- State after the leading-zero loop `EZ`. -/
structure V9Ez where
  /-- `a0` -/
  win : Word
  /-- `a4` -/
  width : Word
  /-- `t3` -/
  pos : Word
  /-- cycles in `EZ` -/
  cost : Nat
  deriving DecidableEq

/-- The leading-zero loop from `EZ` (`a0 = v`, `a4 = a`, `t3 = p`) to its exit. -/
def v9Ez : Nat → Word → Word → Word → Option V9Ez
  | 0, _, _, _ => none
  | fuel + 1, v, a, p =>
      if BitVec.slt (v <<< 1) 0#64 then some ⟨v <<< 1, a + 1#64, p + 1#64, 4⟩
      else (v9Ez fuel (v <<< 1) (a + 1#64) (p + 1#64)).map fun r => { r with cost := 4 + r.cost }

/-- State at `SKIPF`. -/
structure V9Top where
  /-- `a2`: the skip -/
  skip : Word
  /-- `a4` -/
  width : Word
  /-- `t3` -/
  pos : Word
  /-- cycles from `TOP` to `SKIPF` -/
  cost : Nat
  deriving DecidableEq

/-- The skip reader from `TOP` (`a0 = v`, `a4 = a`, `t3 = p`) to `SKIPF`. -/
def v9Top : Nat → Word → Word → Word → Option V9Top
  | 0, _, _, _ => none
  | fuel + 1, v, a, p =>
      if v >>> ((0#64 - a).toNat % 64) = 0#64 then
        match v9Ez 16 v 1#64 p with
        | none => none
        | some e => (v9Top fuel e.win e.width e.pos).map fun r => { r with cost := 4 + e.cost + 1 + r.cost }
      else some ⟨v >>> ((0#64 - a).toNat % 64), a, p, 3⟩

/-- The walk from `PAIR` with `t2`, `t6`, `t3 = p`: the final `t2` and the cycles up to the `DONE` branch
    (the closing `jalr` excluded). -/
def v9Walk : Nat → Word → Word → Word → Option (Word × Nat)
  | 0, _, _, _ => none
  | fuel + 1, t2, t6, p =>
      match v9Peek 16 p 3#64 with
      | none => none
      | some k =>
        if BitVec.slt (t6 - BitVec.ofNat 64 (3 * k.zeros) - k.field) 0#64 then some (t2, 4 + k.cost)
        else
          match v9Top 2 (k.win <<< 2) k.width k.pos with
          | none => none
          | some t =>
            (v9Walk fuel (t2 + t.skip) (t6 - BitVec.ofNat 64 (3 * k.zeros) - k.field) (t.pos + t.width)).map
              fun r => (r.1, 4 + k.cost + t.cost + 3 + r.2)

/-- Worst walk over all `5,352` entries (cycles from the first `PAIR` to the `DONE` branch). -/
def v9MaxWalkCycles : Nat := 6393

/-- `n` rows from `j` on: the rank `ra + j + ex` is `d180SelN (a + j)`. -/
def v9Rows (a ra : Nat) (ex : Word) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, j =>
      ((BitVec.ofNat 64 ra + BitVec.ofNat 64 j + ex).toNat == d180SelN (a + j)) && v9Rows a ra ex n (j + 1)

/-- One pass over an anchor block (`a` first index, `len` entries, anchor rank `ra`): `J` entries
    passed, `ex` the sum of skips, `p` the bit position at `PAIR`, `c` the cycles so far. Every entry
    ending in a pair is checked against `d180SelN`, and the cycles to its `DONE` branch against the bound. -/
def v9CheckFrom (a len ra : Nat) : Nat → Nat → Word → Word → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, J, ex, p, c =>
      match v9Peek 16 p 3#64 with
      | none => false
      | some k =>
        decide (3 * k.zeros + k.field.toNat ≤ 64) &&
        v9Rows a ra ex (min (J + (3 * k.zeros + k.field.toNat)) len - J) J &&
        decide (c + (4 + k.cost) ≤ v9MaxWalkCycles) &&
        (decide (len ≤ J + (3 * k.zeros + k.field.toNat)) ||
          match v9Top 2 (k.win <<< 2) k.width k.pos with
          | none => false
          | some t => v9CheckFrom a len ra fuel (J + (3 * k.zeros + k.field.toNat)) (ex + t.skip)
              (t.pos + t.width) (c + (4 + k.cost + t.cost + 3)))

def v9CheckBlock (b : Nat) : Bool :=
  if b < 11 then
    v9CheckFrom (512 * b) (min 512 (5352 - 512 * b)) (v9Half (1484 + 4 * b)) 256 0 0#64
      (BitVec.ofNat 64 (v9Half (1486 + 4 * b))) 0
  else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem v9Check : allBelow v9CheckBlock 0 4 = true := by decide +kernel

theorem v9Rows_spec {a ra : Nat} {ex : Word} :
    ∀ {n j : Nat}, v9Rows a ra ex n j = true →
      ∀ i < n, (BitVec.ofNat 64 ra + BitVec.ofNat 64 (j + i) + ex).toNat = d180SelN (a + (j + i))
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, j, h, i, hi => by
    rw [v9Rows, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := v9Rows_spec h.2 i (by omega)
      rwa [show j + 1 + i = j + (i + 1) by omega] at this

theorem v9_t6_sub (m d : Nat) (f : Word) (_hm : m < 2 ^ 62) (hd : d ≤ 64) (hf : f.toNat ≤ 64) :
    BitVec.ofNat 64 m - BitVec.ofNat 64 d - f = BitVec.ofNat 64 m - BitVec.ofNat 64 (d + f.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem v9_slt_sub (m d : Nat) (hm : m < 2 ^ 62) (hd : d < 2 ^ 62) :
    BitVec.slt (BitVec.ofNat 64 m - BitVec.ofNat 64 d) 0#64 = decide (m < d) := by
  rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_decide, decide_eq_decide, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem v9_sub_ofNat (m d : Nat) (hm : m < 2 ^ 64) (hdm : d ≤ m) :
    BitVec.ofNat 64 m - BitVec.ofNat 64 d = BitVec.ofNat 64 (m - d) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- From a passing block pass, every entry `j` of the block is found by the walk from `PAIR`. -/
theorem v9CheckFrom_spec {a len ra : Nat} (hlen : len ≤ 512) :
    ∀ (fuel J : Nat) (ex p : Word) (c j : Nat), v9CheckFrom a len ra fuel J ex p c = true →
      J ≤ j → j < len →
      ∃ r cw, v9Walk fuel (BitVec.ofNat 64 ra + BitVec.ofNat 64 j + ex) (BitVec.ofNat 64 (j - J)) p =
          some (r, cw) ∧ r.toNat = d180SelN (a + j) ∧ c + cw ≤ v9MaxWalkCycles := by
  intro fuel
  induction fuel with
  | zero => intro J ex p c j h; simp [v9CheckFrom] at h
  | succ fuel ih =>
    intro J ex p c j h hJ hj
    rw [v9CheckFrom] at h
    cases hk : v9Peek 16 p 3#64 with
    | none => rw [hk] at h; simp at h
    | some k =>
      rw [hk] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hn64, hrows⟩, hcost⟩, hrest⟩ := h
      have hsub := v9_t6_sub (j - J) (3 * k.zeros) k.field (by omega) (by omega) (by omega)
      by_cases hlt : j < J + (3 * k.zeros + k.field.toNat)
      · have hslt : BitVec.slt (BitVec.ofNat 64 (j - J) - BitVec.ofNat 64 (3 * k.zeros) - k.field) 0#64 = true := by
          rw [hsub, v9_slt_sub _ _ (by omega) (by omega), decide_eq_true_eq]
          omega
        refine ⟨BitVec.ofNat 64 ra + BitVec.ofNat 64 j + ex, 4 + k.cost, ?_, ?_, by omega⟩
        · rw [v9Walk, hk]
          simp only [hslt, if_true]
        · have := v9Rows_spec hrows (j - J) (by omega)
          rwa [show J + (j - J) = j by omega] at this
      · have hslt : BitVec.slt (BitVec.ofNat 64 (j - J) - BitVec.ofNat 64 (3 * k.zeros) - k.field) 0#64 = false := by
          rw [hsub, v9_slt_sub _ _ (by omega) (by omega), decide_eq_false_iff_not]
          omega
        have ht6 : BitVec.ofNat 64 (j - J) - BitVec.ofNat 64 (3 * k.zeros) - k.field =
            BitVec.ofNat 64 (j - (J + (3 * k.zeros + k.field.toNat))) := by
          rw [hsub, v9_sub_ofNat _ _ (by omega) (by omega)]
          congr 1
          omega
        rcases hrest with hdone | hcont
        · omega
        · cases ht : v9Top 2 (k.win <<< 2) k.width k.pos with
          | none => rw [ht] at hcont; simp at hcont
          | some t =>
            rw [ht] at hcont
            obtain ⟨r, cw, hw, hr, hc⟩ := ih _ _ _ _ j hcont (by omega) hj
            have hw' : v9Walk fuel (BitVec.ofNat 64 ra + BitVec.ofNat 64 j + ex + t.skip)
                (BitVec.ofNat 64 (j - (J + (3 * k.zeros + k.field.toNat)))) (t.pos + t.width) = some (r, cw) := by
              rw [BitVec.add_assoc (BitVec.ofNat 64 ra + BitVec.ofNat 64 j)]
              exact hw
            refine ⟨r, 4 + k.cost + t.cost + 3 + cw, ?_, hr, by omega⟩
            rw [v9Walk, hk]
            simp only [hslt, Bool.false_eq_true, ↓reduceIte]
            simp only [ht, ht6, hw', Option.map_some]

/-- Every legal index: the walk from its anchor returns `d180Sel k` within `v9MaxWalkCycles`. -/
theorem v9Lookup_spec (k : Nat) (hk : k < 5352) :
    ∃ r c, v9Walk 256 (BitVec.ofNat 64 (v9Half (1484 + 4 * (k / 512))) + BitVec.ofNat 64 (k % 512))
        (BitVec.ofNat 64 (k % 512)) (BitVec.ofNat 64 (v9Half (1486 + 4 * (k / 512)))) = some (r, c) ∧
      r.toNat = d180Sel k ∧ c ≤ v9MaxWalkCycles := by
  have hb : k / 512 < 11 := by omega
  have hblock := allBelow_spec v9CheckBlock 4 0 v9Check (k / 512) (by omega)
  simp only [Nat.zero_add, v9CheckBlock, hb, if_true] at hblock
  obtain ⟨r, c, hw, hr, hc⟩ := v9CheckFrom_spec (by omega) 256 0 0#64 _ 0 (k % 512) hblock
    (by omega) (by omega)
  have hi : 512 * (k / 512) + k % 512 = k := Nat.div_add_mod k 512
  refine ⟨r, c, ?_, ?_, by omega⟩
  · simpa only [BitVec.add_zero, Nat.sub_zero] using hw
  · rw [hr, hi]
    exact (d180SelByte_eq k hk).symm

end ShrincsGolfCandidate.Bgs4
