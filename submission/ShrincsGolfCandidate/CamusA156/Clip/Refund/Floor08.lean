-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Clip.Refund.Linkage
import ShrincsGolfCandidate.CamusText.MathBlocks

set_option autoImplicit false
set_option maxRecDepth 55000
set_option maxHeartbeats 0
set_option exponentiation.threshold 8192
set_option Elab.async false

noncomputable section
namespace A156.ClipClosed.Refunds.Duplex.Counters
namespace FloorPacking
set_option exponentiation.threshold 1048576

private def pack (w N : Nat) (f : Nat → Nat) (k : Nat) :=
  @Nat.rec (fun _ ↦ Nat) 0 (fun i x ↦ (x <<< w) + f (N - 1 - i)) k

private theorem pack_next (w N : Nat) (f : Nat → Nat) (k : Nat) :
    pack w N f (k + 1) = (pack w N f k <<< w) + f (N - 1 - k) := rfl

private theorem pack_bound {w N : Nat} {f : Nat → Nat} (h : ∀ i, f i < 2 ^ w) (k : Nat) :
    pack w N f k < 2 ^ (w * k) := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [pack_next, Nat.shiftLeft_eq, Nat.mul_succ, Nat.pow_add]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mp
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (h _),
      Nat.zero_add]
    exact ih

private theorem read_pack {w N : Nat} {f : Nat → Nat} (h : ∀ i, f i < 2 ^ w)
    {k i : Nat} (hk : k ≤ N) (hi : i < k) :
    (pack w N f k >>> (w * i)) &&& mask w = f (N - k + i) := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pack_next, Nat.shiftLeft_eq, Nat.add_comm]
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.shiftRight_zero, mask, Nat.shiftLeft_eq, Nat.one_mul,
          Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (h _)]
      congr 1
      omega
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm (w * i), Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ w,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (h _), Nat.zero_add,
          ih (by omega) (by omega)]
      congr 1
      omega

-- Each slot describes its five coordinates in base eight. The kernel checks this inverse
-- against serial on every valid coordinate before it is used in the round-trip proof.
private def coord (i k : Nat) := (0x4202442088011020212040408801080200040116092c825804b0816482c105a00b2016002c049025220a4014820912120424804880900120132096482c80590832486410ca0192032006406182832106020c22192430486810c82180430c06500c201a2032406080d801a0032006000c065028a21140228225124a04948128825004a0c145028205220a24140829805200a20140028068829121220244228925104a2814482880510c225044208a21124220845808a0112022004408102c22184030824112820504820884100820c84510822122422484090982120422084010840116020c049008a0104026404880890102028004c00900110020004042416490c90192122494482894112422404486492892112512492490492c125024904900922024b04860948125024204b20944124824104c00960128024804800902820c04880810109824b04160a0c121820304340948109028a04940828161028204840808110825904320a44128821105920a24124820906020b041408241040208a013002200530096010c02d005200940108030805900a20124020806800c001600280048008001 >>> (15 * i + 3 * k)) &&& 7

private def entry (f : Child) (i : Nat) :=
  snap f (coord i 0) (coord i 1) (coord i 2) (coord i 3) (coord i 4)

private def block (f : Child) (i : Nat) :=
  pack 65536 16 (fun j ↦ entry f (16 * i + j)) 16

private def store (f : Child) := pack 1048576 15 (block f) 15

private def check (n a b c d : Nat) :=
  let j := serial n a b c d
  decide (j < 226 ∧ coord j 0 = n ∧ coord j 1 = a ∧ coord j 2 = b ∧
    coord j 3 = c ∧ coord j 4 = d)

private theorem layout :
    (seqB 4 fun i ↦ seqB (4-i) fun a ↦ seqB (6-i-a) fun b ↦
      seqB (6-i-a-b) fun c ↦ seqB (6-i-a-b-c) fun d ↦ check (i+1) a b c d) = true := by
  decide +kernel

private theorem all_true {n : Nat} {P : Nat → Bool} (h : ∀ i < n, P i = true) :
    seqB n P = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (seqB n P && P n) = true
    exact Bool.and_eq_true_iff.mpr ⟨ih (fun i hi ↦ h i (by omega)), h n (by omega)⟩

private theorem read {f : Child} (h : ∀ i, entry f i < 2 ^ 65536) {j : Nat} (hj : j < 226) :
    (chunk (store f) (j/16) >>> (65536 * (j%16))) &&& mask 65536 = entry f j := by
  have hb (i : Nat) : block f i < 2 ^ 1048576 :=
    pack_bound (N := 16) (w := 65536) (f := fun k ↦ entry f (16*i+k)) (fun _ ↦ h _) 16
  rw [chunk, store, read_pack hb (Nat.le_refl 15) (by omega), Nat.sub_self, Nat.zero_add,
      block, read_pack (fun k ↦ h (16*(j/16)+k)) (Nat.le_refl 16) (by omega),
      Nat.sub_self, Nat.zero_add, Nat.div_add_mod]

private theorem fits (u q t : Nat) (g : Child) (n a b c d : Nat) :
    earn u q t g n a b c d < 2 ^ 65536 := by
  unfold earn
  split
  · unfold roundBits
    apply Nat.lt_of_le_of_lt Nat.and_le_right
    let k := min 512 (96*(13-t))
    have he (w : Nat) : mask w = 2 ^ w - 1 := by rw [mask, Nat.shiftLeft_eq, Nat.one_mul]
    have small : mask 62 ≤ mask 128 := by decide
    refine Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (copies 128 k) small) ?_
    refine Nat.lt_of_le_of_lt (Nat.mul_div_le (mask (128*k)) (mask 128)) ?_
    rw [he]
    exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
      (Nat.pow_le_pow_right (by decide) (by have := Nat.min_le_left 512 (96*(13-t)); omega))
  · exact Nat.two_pow_pos _

private theorem saved_apply {α : Type} (x : Nat) (g : Nat → α) : saved x g = g x := rfl

private theorem field (x n a b c d : Nat) :
    snap (unpackLow x) n a b c d =
      (chunk x (serial n a b c d / 16) >>> (65536 * (serial n a b c d % 16))) &&& mask 65536 :=
  rfl

private theorem correct (f : Child) (hf : ∀ n a b c d, f n a b c d < 2 ^ 65536) :
    same (unpackLow (store f)) f = true := by
  have bounded (j : Nat) : entry f j < 2 ^ 65536 := by
    simp only [entry, snap, saved_apply]
    exact hf ..
  unfold same
  apply all_true
  intro i hi
  apply all_true
  intro a ha
  apply all_true
  intro b hb
  apply all_true
  intro c hc
  apply all_true
  intro d hd
  have h := seq_true (seq_true (seq_true (seq_true (seq_true layout i hi) a ha) b hb) c hc) d hd
  unfold check at h
  dsimp only at h
  obtain ⟨hj,h0,h1,h2,h3,h4⟩ := of_decide_eq_true h
  apply beq_iff_eq.mpr
  have hentry : entry f (serial (i+1) a b c d) = snap f (i+1) a b c d := by
    rw [entry, h0, h1, h2, h3, h4]
  exact (field (store f) (i+1) a b c d).trans ((read bounded hj).trans hentry)

private theorem step (u q t : Nat) (g : Child) (k : Nat) :
    same (unpackLow (store (tick u q t g (k+1)))) (tick u q t g (k+1)) = true := by
  rw [tick_next]
  exact correct _ (fits u q (t-(k+1)) (tick u q t g k))

-- Keep the value and its certificate together. A consumer can project the proof without
-- evaluating the checkpoint, and can evaluate the value once across all six columns.
def checkpoint (u q t : Nat) (g : Child) (k : Nat) :
    { x : Nat // same (unpackLow x) (tick u q t g (k+1)) = true } :=
  ⟨store (tick u q t g (k+1)), step u q t g k⟩

end FloorPacking

namespace Floor08

def cash9 : Nat := (FloorPacking.checkpoint 16 8 13 seed 3).val
theorem pass9 : same (unpackLow cash9) (tick 16 8 13 seed 4) = true :=
  (FloorPacking.checkpoint 16 8 13 seed 3).property

def cash6 : Nat := (FloorPacking.checkpoint 16 8 9 (unpackLow cash9) 2).val
theorem pass6 : same (unpackLow cash6) (tick 16 8 9 (unpackLow cash9) 3) = true :=
  (FloorPacking.checkpoint 16 8 9 (unpackLow cash9) 2).property

def cash4 : Nat := (FloorPacking.checkpoint 16 8 6 (unpackLow cash6) 1).val
theorem pass4 : same (unpackLow cash4) (tick 16 8 6 (unpackLow cash6) 2) = true :=
  (FloorPacking.checkpoint 16 8 6 (unpackLow cash6) 1).property

theorem exact_at {u : Nat} (hu : u = 16 ∨ u = 32) : Later (unpackLow cash4) (gain u 8 9) := by
  have base : Later seed (gain u 8 0) := usual_later seed
  have p9 : Later (unpackLow cash9) (gain u 8 4) :=
    carry_late (k:=4) hu base (by decide) pass9
  have p6 : Later (unpackLow cash6) (gain u 8 7) :=
    carry_late (k:=3) hu p9 (by decide) pass6
  exact carry_late (k:=2) hu p6 (by decide) pass4

def refund16 : Nat := 0x186e1df2b87157982bb4550b77fd80e67db85c0bcb00000000000000000000000000000016b82009f53d0ba24aece921311c189a3cd509f598000000000000000000000000000000151f92b67af3aaa098f679347de88a8815a91f430400000000000000000000000000000013ae84766e4334959f7fc2c0d9bfaa32445e5749ac00000000000000000000000000000012766b155d0325411069988ec8c92fe20978de21eb000000000000000000000000000000119408bfde61e842864899758868ba83b34f7675900000000000000000000000000000000513c0ddfe9c2dc0f65e3d10915d13890db7d4057800000000000000000000000000000004b6d16bbb4f390f89734cd4c9be69a8a86254a798000000000000000000000000000000045efed2abaac32cf205f1934b3c0ae7907afe2f9c000000000000000000000000000000040d771f92d13867486c88bcc1cc4b0a2962b58d3f00000000000000000000000000000003c560c2293cf7d596cacfce8dd9aa377dc42e96ca000000000000000000000000000000038d54027ecef2bc46449da094459cc9e0747938c80000000000000000000000000000000373a04fef49145656b1ee0cd871260c394a53c76900000000000000000000000000000000100f191427920b1bc8a42f644aa9cbdb0b269dd8000000000000000000000000000000000f4a3905cd56fd27425a73d8249cdc16d48d73bc000000000000000000000000000000000e79a487975bae938b15f2123c7b898e59da9d96000000000000000000000000000000000da0f86071c736bea954b5105b43a666438cf0da000000000000000000000000000000000cc626b1d397c143fbc29a1368624ad68357aaa2000000000000000000000000000000000bf451b4f266f2f9368d16fbc5d9a0e99a0255cd000000000000000000000000000000000b3d2e8225f5cd8a188dbeec38692275be883b0f000000000000000000000000000000000b14b4922ef96adc1ac80be0c7358680cd082f38
def refund32 : Nat := 0x19d7ed78823324dd1414f12a376dfafb9dfe08dd32000000000000000000000000000000181d2feb6e1ce7edcf5e4d1f20f3116c4ee503b22c000000000000000000000000000000167ef121f269538a9eb9400820bd407dd18061f7a2000000000000000000000000000000150788898b1b6e54cf927aa2bd96ea62ca38c2fad000000000000000000000000000000013c8bf52734705e6277a3862928ae75182001208ce00000000000000000000000000000012df734e5601edb31427625ed4793d49b7df7c50fc00000000000000000000000000000005547d2411ea2ca96de690fa569625b281804c242400000000000000000000000000000004f8e532d237862dbf9dd58461e750b3c9b7dba86000000000000000000000000000000004a1f59d92f42b42884e6c3ca95ba6bcc4c9f8d4680000000000000000000000000000000450e7bf0b9527bd6b71f9db8df5f77f4de033ac3f0000000000000000000000000000000408efb174541be60215b80e45d1e968c4a61b3d9600000000000000000000000000000003d0a5dc3d88fe3d4a0f43db6b57a96d5e7796182e00000000000000000000000000000003b5b5cb7174a9e4d067e51992239a8e0a13f321370000000000000000000000000000000010460e8b9f54e17f4e939252fd02579934c898700000000000000000000000000000000010077b00bda8bc6a0da07f82cc5197b8ef98b9d0000000000000000000000000000000000fac1e7004a2c1f2643b163d68ef534b862ad1ee000000000000000000000000000000000f38de02f74e6d0af60ac55b39509358f87a473f000000000000000000000000000000000eb5afed749a05ba67f85e9c8e71f0c366cf834d000000000000000000000000000000000e31c2bdc889d21e94eae980c958f22749c79b8f000000000000000000000000000000000dc6b7ba19c70870962786b185f61f4b8653e0be000000000000000000000000000000000e1a8f06d661afa5827fe23218ef6f0851d5dbe8

end Floor08

end A156.ClipClosed.Refunds.Duplex.Counters


