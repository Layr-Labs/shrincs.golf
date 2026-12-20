-- Modified 2026-12-19 (Yukon, signer 2B): fresh/hit budgets and `once`/`attempt` for the walk pair's trace step.
-- Modified 2026-12-19 (Yukon, signer M1): `fresh`/`hit` include the chain loop's leaf cost; `sg_prices` and `envelope` follow.
-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.SkelParams
import ShrincsGolfCandidate.S2795.Machine.Base
import ShrincsGolfCandidate.S54.Sampler

/-! The signer's 91-bit salt sampler and advance. Both instruction blocks
are straight-line and relocatable. Registers s0:s1 and s2:s3 hold the
current salt and the nonzero stride in little-endian order. -/
namespace ShrincsGolfCandidate.S2769.Machine.StrideRun

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S54

set_option maxRecDepth 6000
set_option maxHeartbeats 800000

def samplerCode : List (BitVec 32) := [
  0x00053403#32, 0x00853483#32, 0x01b4d313#32, 0x02549493#32, 0x0254d493#32,
  0x02d00393#32, 0x02730333#32, 0x00640433#32, 0x00643333#32, 0x006484b3#32,
  0xfd343313#32, 0x00134313#32, 0x00648333#32, 0x01b35313#32, 0x40600333#32,
  0x02d37313#32, 0x00640433#32, 0x00643333#32, 0x006484b3#32, 0x02549493#32,
  0x0254d493#32, 0x01053903#32, 0x01853983#32, 0x01b9d313#32, 0x02599993#32,
  0x0259d993#32, 0x02e00393#32, 0x02730333#32, 0x00690933#32, 0x00693333#32,
  0x006989b3#32, 0xfd293313#32, 0x00134313#32, 0x00698333#32, 0x01b35313#32,
  0x40600333#32, 0x02e37313#32, 0x00690933#32, 0x00693333#32, 0x006989b3#32,
  0x02599993#32, 0x0259d993#32, 0x00190913#32, 0x00193313#32, 0x006989b3#32]

shrincs_block samplerBlock := symRun {} samplerCode 0x1000#64 48

def advanceCode : List (BitVec 32) := [
  0x01240433#32, 0x01243333#32, 0x013484b3#32, 0x006484b3#32, 0xfd343313#32,
  0x00134313#32, 0x00648333#32, 0x01b35313#32, 0x40600333#32, 0x02d37313#32,
  0x00640433#32, 0x00643333#32, 0x006484b3#32, 0x02549493#32, 0x0254d493#32]

shrincs_block advanceBlock := symRun {} advanceCode 0x1000#64 48

def value (x y : Word) : Nat := x.toNat + 2^64 * y.toNat

def carry (x y : Word) : Word := if (x+y).ult y then 1 else 0

private theorem carry_eq (x y : Word) :
    (x+y).toNat + 2^64 * (carry x y).toNat = x.toNat + y.toNat ∧
    (carry x y).toNat ≤ 1 := by
  have := x.isLt
  have := y.isLt
  simp only [carry, BitVec.ult, decide_eq_true_eq, BitVec.toNat_add]
  split <;> simp only [BitVec.reduceToNat] <;> omega

/-- Select k if the two limbs reach 2^91 - k. -/
def correction (x y : Word) (k : Nat) : Word :=
  let b : Word := if x.ult (BitVec.ofNat 64 (2^64-k)) then 1 else 0
  (0 - ((y + (b ^^^ 1)) >>> 27)) &&& BitVec.ofNat 64 k

private theorem correction_eq (x y : Word) (k : Nat) (hk : k = 45 ∨ k = 46)
    (h : value x y < 2 * (2^91-k)) :
    correction x y k = if value x y < 2^91-k then 0 else BitVec.ofNat 64 k := by
  have := x.isLt
  let b : Word := if x.ult (BitVec.ofNat 64 (2^64-k)) then 1 else 0
  have e : (y + (b ^^^ 1)) >>> 27 =
      (if value x y < 2^91-k then (0 : Word) else 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
      b, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]
    unfold value at *
    split_ifs <;> simp only [BitVec.reduceXOr, BitVec.reduceToNat] <;> omega
  change ((0 : Word) - ((y + (b ^^^ 1)) >>> 27)) &&& BitVec.ofNat 64 k = _
  rw [e]
  split <;> rcases hk with rfl | rfl <;> rfl

def reduce (x y : Word) (k : Nat) : Word × Word :=
  let c := correction x y k
  (x+c, ((y + carry x c) <<< 37) >>> 37)

theorem reduce_eq (x y : Word) (k : Nat) (hk : k = 45 ∨ k = 46)
    (h : value x y < 2 * (2^91-k)) :
    value (reduce x y k).1 (reduce x y k).2 = value x y % (2^91-k) := by
  have hc := carry_eq x (correction x y k)
  simp only [reduce, value, bv_shl_shr_toNat _ _ (by decide : 37 < 64), BitVec.toNat_add
    (x := y)]
  rw [correction_eq x y k hk h] at hc ⊢
  have := x.isLt
  unfold value at *
  split_ifs at hc ⊢
  · rw [Nat.mod_eq_of_lt (by assumption : x.toNat + 2^64 * y.toNat < 2^91-k)]
    simp only [BitVec.reduceToNat] at hc
    have hb : (y.toNat + (carry x 0).toNat) % 2^64 < 2^27 := by omega
    rw [Nat.mod_eq_of_lt hb]
    omega
  · rcases hk with rfl | rfl <;> simp only [BitVec.toNat_ofNat] at hc <;> omega

/-- Fold the high 37 bits of a 128-bit input down once, using
2^91 = k modulo 2^91-k. Both possible products fit one register. -/
def half (x y : Word) (k : Nat) : Word × Word :=
  let z := (y >>> 27) * BitVec.ofNat 64 k
  reduce (x+z) (((y <<< 37) >>> 37) + carry x z) k

theorem half_eq (x y : Word) (k : Nat) (hk : k = 45 ∨ k = 46) :
    value (half x y k).1 (half x y k).2 = value x y % (2^91-k) := by
  let z := (y >>> 27) * BitVec.ofNat 64 k
  let high := ((y <<< 37) >>> 37) + carry x z
  have hz : z.toNat = y.toNat / 2^27 * k := by
    have := y.isLt
    simp only [z, BitVec.toNat_mul, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      BitVec.toNat_ofNat]
    rcases hk with rfl | rfl <;> omega
  have hc := carry_eq x z
  rw [hz] at hc
  have hx := x.isLt
  have hy := y.isLt
  have hh : high.toNat = y.toNat % 2^27 + (carry x z).toNat := by
    rw [show high = _ from rfl, BitVec.toNat_add, bv_shl_shr_toNat _ 37 (by decide)]
    omega
  have h : value (x+z) high < 2 * (2^91-k) := by
    unfold value
    rcases hk with rfl | rfl <;> omega
  have he : value x y = value (x+z) high + (2^91-k) * (y.toNat / 2^27) := by
    unfold value
    rcases hk with rfl | rfl <;> omega
  exact (reduce_eq _ _ _ hk h).trans (by rw [he, Nat.add_mul_mod_self_left])

def advance (x y u v : Word) : Word × Word :=
  reduce (x+u) (y+v+carry x u) 45

theorem advance_eq (x y u v : Word) (hx : value x y < modulus) (hu : value u v < modulus) :
    value (advance x y u v).1 (advance x y u v).2 = (value x y + value u v) % modulus := by
  have hc := carry_eq x u
  have he : value (x+u) (y+v+carry x u) = value x y + value u v := by
    unfold value modulus at *
    rw [BitVec.toNat_add (y+v), BitVec.toNat_add y]
    omega
  have h : value (x+u) (y+v+carry x u) < 2 * modulus := by omega
  exact (reduce_eq _ _ 45 (Or.inl rfl) h).trans (by rw [he]; rfl)

def Holds (s : MachineState) (seed : Seed) (i : Nat) : Prop :=
  value (s.getReg .x8) (s.getReg .x9) = (lineG seed i).val ∧
  value (s.getReg .x18) (s.getReg .x19) = seed.2.val.val

theorem advance_run {im : Image} {pc : Word} (code : CodeAt im pc advanceCode)
    (s : MachineState) (hp : s.pc = pc) (seed : Seed) (i : Nat) (hs : Holds s seed i) :
    ∃ t, Steps im s 15 15 t ∧ t.pc = pc + 60 ∧ Holds t seed (i+1) ∧
      RegsPreserved [.x6,.x8,.x9] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  refine ⟨_, symRun_reloc advanceBlock (by decide) code s hp trivial,
    bv_reloc_pc0 pc 60, ⟨?_, hs.2⟩, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  have he : lineG seed (i+1) = lineG seed i + seed.2.val := by
    simp [lineG, add_mul, add_assoc]
  have h := advance_eq (s.getReg .x8) (s.getReg .x9) (s.getReg .x18) (s.getReg .x19)
    (hs.1.trans_lt (ZMod.val_lt _)) (hs.2.trans_lt (ZMod.val_lt _))
  rw [hs.1, hs.2, ← ZMod.val_add, ← he] at h
  exact h

/-- The four little-endian words written by HASH. -/
structure Answer (s : MachineState) (x : BitVec 256) : Prop where
  w0 : s.getMem 0x1040#64 = x.extractLsb' 0 64
  w1 : s.getMem 0x1048#64 = x.extractLsb' 64 64
  w2 : s.getMem 0x1050#64 = x.extractLsb' 128 64
  w3 : s.getMem 0x1058#64 = x.extractLsb' 192 64

/-- The sampler starts with a0 pointing to the private answer. -/
structure Reply (s : MachineState) (x : BitVec 256) : Prop extends Answer s x where
  ptr : s.getReg .x10 = 0x1040#64

private theorem seed_eq (x : BitVec 256) (a b c d : Word)
    (lo : value a b = x.toNat % 2^128) (hi : value c d = x.toNat / 2^128) :
    let r := half a b 45
    let u := half c d 46
    value r.1 r.2 = (lineG (seedOf x) 0).val ∧
    value (u.1+1) (u.2+carry u.1 1) = (seedOf x).2.val.val := by
  intro r u
  constructor
  · rw [half_eq _ _ _ (Or.inl rfl), lo]
    simp only [lineG, seedOf, Nat.cast_zero, zero_mul, add_zero, ZMod.val_natCast]; rfl
  · have hh : value u.1 u.2 = (x.toNat / 2^128) % (modulus - 1) := by
      rw [half_eq _ _ _ (Or.inr rfl), hi]; rfl
    have hc := carry_eq u.1 1
    change _ = (ShrincsGolfCandidate.S54.step (x.toNat / 2^128)).val.val
    rw [step_val, ← hh]
    have hn := Nat.mod_lt (x.toNat / 2^128) (show 0 < modulus - 1 by decide)
    unfold value modulus at *
    rw [BitVec.toNat_add u.2]
    simp only [BitVec.reduceToNat] at hc
    omega

theorem sampler_run {im : Image} {pc : Word} (code : CodeAt im pc samplerCode)
    (s : MachineState) (hp : s.pc = pc) (x : BitVec 256) (hx : Reply s x) :
    ∃ t, Steps im s 45 51 t ∧ t.pc = pc + 180 ∧ Holds t (seedOf x) 0 ∧
      RegsPreserved [.x6,.x7,.x8,.x9,.x18,.x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have ho : samplerBlock.res.obligs s := by
    simp only [Result.obligs, samplerBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx.ptr]
    decide
  refine ⟨_, symRun_reloc samplerBlock (by decide) code s hp ho,
    bv_reloc_pc0 pc 180, ?_, SymState.regsPreserved rfl s _, fun _ => rfl⟩
  apply seed_eq x (s.getMem (s.getReg .x10)) (s.getMem (s.getReg .x10 + 8))
    (s.getMem (s.getReg .x10 + 16)) (s.getMem (s.getReg .x10 + 24))
  · rw [hx.ptr, hx.w0, show 0x1040#64 + 8 = 0x1048#64 by rfl, hx.w1]
    simp only [value, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega
  · rw [hx.ptr, show 0x1040#64 + 16 = 0x1050#64 by rfl,
      show 0x1040#64 + 24 = 0x1058#64 by rfl, hx.w2, hx.w3]
    have := x.isLt
    simp only [value, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    omega

/-- Bridge from the stride game to the indexed signer's salt. -/
theorem salt_eq (x : BitVec 256) (i : Nat) :
    (saltAt (saltSeed x) i).toNat = (lineG (seedOf x) i).val := by
  let z := saltSeed x
  have he : lineG (seedOf x) i = ((z.start + i * z.step : Nat) : Salt) := by
    rw [Nat.cast_add, Nat.cast_mul]
    unfold lineG
    congr 1
    · apply ZMod.val_injective
      change ((↑(x.toNat % 2^128 : Nat) : Salt)).val = ((↑z.start : Salt)).val
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt
        (show z.start < modulus from Nat.mod_lt _ (by decide))]
      rfl
    · congr 1
      apply ZMod.val_injective
      change (ShrincsGolfCandidate.S54.step (x.toNat / 2^128)).val.val = ((↑z.step : Salt)).val
      rw [step_val, ZMod.val_natCast]
      have h := Nat.mod_lt (x.toNat / 2^128) (show 0 < modulus - 1 by decide)
      change _ = (1 + x.toNat / 2^128 % (modulus - 1)) % modulus
      rw [Nat.mod_eq_of_lt (by omega : 1 + x.toNat / 2^128 % (modulus - 1) < modulus)]
      omega
  rw [he, ZMod.val_natCast, saltAt, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt ((Nat.mod_lt _ (show 0 < SALT_P by decide)).trans (by decide))

theorem Holds.words {s : MachineState} {x : BitVec 256} {i : Nat} (hs : Holds s (seedOf x) i) :
    let r := saltAt (saltSeed x) i
    s.getReg .x8 = r.extractLsb' 0 64 ∧
    s.getReg .x9 = (r.extractLsb' 64 SALT_HI).setWidth 64 := by
  intro r
  have he : value (s.getReg .x8) (s.getReg .x9) = r.toNat := hs.1.trans (salt_eq x i).symm
  have hl := (s.getReg .x8).isLt
  have hr : r.toNat < 2^91 := r.isLt
  unfold value at he
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
      SALT_HI, SALT_BITS] <;> omega

theorem salt_unique (x : BitVec 256) :
    Set.InjOn (saltAt (saltSeed x)) (Set.Iio M_FTS) := by
  intro i hi j hj eq
  have he := congrArg BitVec.toNat eq
  rw [salt_eq, salt_eq] at he
  have hz : (i : Salt) = (j : Salt) := mul_right_cancel₀ (seedOf x).2.ne_zero
    (add_left_cancel (show lineG (seedOf x) i = lineG (seedOf x) j from ZMod.val_injective _ he))
  have hi' : i < modulus := lt_trans hi (show M_FTS < modulus by decide)
  have hj' : j < modulus := lt_trans hj (show M_FTS < modulus by decide)
  have hv := congrArg ZMod.val hz
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hv

open ShrincsGolfCandidate.S2795.Wire (wireHMsg)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

def trialCode : List (BitVec 32) := [
  0x00300313#32, 0x006b3023#32, 0x008b3423#32, 0x009b3823#32, 0x000b0513#32,
  0x04000593#32, 0x040b0613#32, 0x00000293#32, 0x00000073#32]

shrincs_block trialBlock := symRun {} (trialCode.take 8) 0x1000#64 10

/-- The suffix of the private PRF_MSG packet is also the suffix of H_MSG. -/
def Suffix (s : MachineState) (msg : Message) : Prop :=
  (∀ i < 4, s.getMem (BitVec.ofNat 64 (0x1018 + 8*i)) = msg.extractLsb' (64*i) 64) ∧
  s.getMem 0x1038#64 = 0

def trialWrites : List (Nat × Nat) := [(0x1000,0x1018),(0x1040,0x1060)]

/-- One complete public digest call, including the precise request, frame
and answer. The salt stays live for success or a later advance. -/
theorem trial_run {im : Image} {pc : Word} (code : CodeAt im pc trialCode)
    (s : MachineState) (hp : s.pc = pc) (base : s.getReg .x22 = 0x1000#64)
    (x : BitVec 256) (i : Nat) (hs : Holds s (seedOf x) i) (msg : Message) (hm : Suffix s msg) :
    SimRun im s (hQuery (wireHMsg (widen (saltAt (saltSeed x) i)) msg)) 9
      (fun t ans c => c = ⟨9,138,1,1⟩ ∧ t.pc = pc + 36 ∧ Answer t ans ∧
        Holds t (seedOf x) i ∧ Suffix t msg ∧
        RegsPreserved [.x5,.x6,.x10,.x11,.x12] s t ∧ MemEqOutside trialWrites s t) := by
  have hc : CodeAt im pc (trialCode.take 8) := by
    have h := CodeAt.sub code 0 8 (by decide)
    rw [show pc + BitVec.ofNat 64 (4 * 0) = pc from BitVec.add_zero pc] at h
    exact h
  have ho : trialBlock.res.obligs s := by
    simp only [Result.obligs, trialBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, base]
    decide
  let u := trialBlock.res.st.toState s (trialBlock.res.pc.eval s + (pc - 0x1000#64))
  have st : Steps im s 8 8 u := symRun_reloc trialBlock (by decide) hc s hp ho
  have pu : u.pc = pc + 32 := bv_reloc_pc0 pc 32
  have hf : fetch im u = some (.base .ECALL) :=
    (CodeAt.fetch_at code 8 0x73#32 rfl u pu).trans decode_ecall
  have h10 : u.getReg .x10 = 0x1000#64 := base
  have h12 : u.getReg .x12 = 0x1040#64 := congrArg (· + 64#64) base
  have hv : hashArgumentsValid u = true :=
    hashArgumentsValid_of u _ _ 1 h10 rfl h12 le_rfl (by decide) (by decide) (by decide) (by decide)
  have mem : ∀ a, u.getMem a =
      if a = 0x1010#64 then s.getReg .x9 else if a = 0x1008#64 then s.getReg .x8
      else if a = 0x1000#64 then 3 else s.getMem a := by
    intro a
    simp only [u, SymState.toState_getMem, trialBlock.res, memEval, Addr.eval, E.eval, base]
    rfl
  have hq : hashInput u = wireHMsg (widen (saltAt (saltSeed x) i)) msg := by
    unfold wireHMsg
    apply hashInput_eq_mkQuery u _ 1 le_rfl _ h10 rfl (by decide) (by decide)
    intro j hj
    rw [mem]
    obtain ⟨lo,hi⟩ := hs.words
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [rfl, lo.trans (widen_lo _).symm, hi.trans (widen_hi _).symm,
      hm.1 0 (by decide), hm.1 1 (by decide), hm.1 2 (by decide), hm.1 3 (by decide), hm.2]
  refine (SimRun.steps_then st (SimRun.of_hash hf rfl hv hq)).conseq le_rfl ?_
  rintro _ ans _ ⟨_, ⟨rfl,rfl⟩, _, rfl⟩ _
  have wr := writeHash_getMem_words u ans
  rw [h12] at wr
  have frame : MemEqOutside trialWrites s (writeHash u ans) := by
    intro a ha
    have h1 := ha (0x1000,0x1018) (by decide)
    have h2 := ha (0x1040,0x1060) (by decide)
    rw [writeHash_getMem_ne, mem]
    · split_ifs <;> first | rfl | subst a; exact absurd h1 (by decide)
    all_goals rw [h12]; rintro rfl; revert h2; decide
  refine ⟨rfl, ?_, ⟨wr.1, wr.2.1, wr.2.2.1, wr.2.2.2⟩,
    hs, ⟨?_, (frame _ (by decide)).trans hm.2⟩, ?_, frame⟩
  · rw [writeHash_pc, pu, BitVec.add_assoc]; rfl
  · intro j hj
    refine (frame _ ?_).trans (hm.1 j hj)
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  · exact (SymState.regsPreserved (st := trialBlock.res.st)
      (clob := [.x5,.x6,.x10,.x11,.x12]) rfl s _).trans
      (writeHash_regsPreserved [] u ans) (by decide) (by decide)

end ShrincsGolfCandidate.S2769.Machine.StrideRun

/-! ### 91-bit signer interface
The old contracts stay available while the images are ported. All cycle
allowances below include HASH. In particular a hit pays for reconstructing
the coefficients and the active leaf, but does not run a fresh list search. -/
namespace ShrincsGolfCandidate.S2769.Machine.SFit

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

def activeBase (l : Nat) : Nat :=
  0x28000 + 24 * (match l with | 0 => 0 | 1 => 1133 | 2 => 2077 | _ => 3210)
def points : Nat := htN 3 * htL 3 * htW 3
def bitmap : Nat := 0x100000 + 16 * points
def cacheEnd : Nat := bitmap + 8 * ((points + 63) / 64)
def retry (i : Nat) := 0xb80000 + i * 0x21000

theorem staging_room :
    0x20000 + 412 * 64 ≤ activeBase 0 ∧
    activeBase 0 + 24 * (53 + 20 * 54) = activeBase 1 ∧
    activeBase 1 + 24 * (2 * 42 + 20 * 43) = activeBase 2 ∧
    activeBase 2 + 24 * (53 + 20 * 54) = activeBase 3 ∧
    activeBase 3 + 4096 ≤ 0x3c000 ∧ 0x3c000 + 22 * 24 ≤ 0x40000 ∧
    0x40000 + 315 * 32 ≤ 0x44000 ∧ 0x44000 + 627 * 24 ≤ 0x48000 ∧
    0x48000 + 1024 * 24 ≤ 0x50000 ∧ 0x50000 + 1024 * 22 * 24 = 0xd4000 ∧
    0xd4000 + 992 * 72 ≤ 0x100000 ∧
    0x40000 + 2 * 992 * 64 ≤ 0x60000 ∧ 0x60000 + 2 * 992 * 32 ≤ 0xd4000 := by
  repeat' constructor <;> decide

theorem cache_room (i : Nat) (hi : i < points) :
    0x100000 + 16*i + 16 ≤ bitmap ∧
    bitmap + 8*(i/64) + 8 ≤ cacheEnd ∧ cacheEnd = 0x6fe5d0 ∧ cacheEnd ≤ 0x700000 := by
  unfold cacheEnd bitmap
  rw [show points = 389752 by rfl] at hi ⊢
  omega

def activeCount (l : Nat) := htL l * htW l - htCut l

theorem active_room (l : Nat) (hl : l < 3) :
    activeBase l + 24 * activeCount l = activeBase (l+1) ∧
    activeBase l % 8 = 0 ∧ activeBase (l+1) ≤ 0x3acf0 := by
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl <;> decide

theorem raw_room {l i : Nat} (hl : l < 4) (hi : i < htCalls l) :
    0x40000 + 32*i + 32 ≤ 0x44000 ∧ (0x40000 + 32*i) % 8 = 0 ∧
    1 + 4096*l + 65536*i < 2^32 := by
  have hm : htCalls l ≤ 315 := by
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
  omega

theorem header_unique {l i l' i' : Nat} (hl : l < 4) (hl' : l' < 4)
    (e : 1 + 4096*l + 65536*i = 1 + 4096*l' + 65536*i') : l = l' ∧ i = i' := by
  omega

/-- Only the top search can borrow retry memory. The other searches end
before retry 0, even with the 32 KiB reserve. -/
theorem phase_room :
    0x700000 + 7000736 + 32768 ≤ 0xeda000 ∧
    0x700000 + 4595200 + 32768 ≤ retry 0 ∧ retry 26 = 0xeda000 ∧
    0xeda000 + 2 * 0x20000 + 2 * 7260 * 16 ≤ 0xf80000 ∧
    0xf80000 + 320 ≤ 0xfa0000 ∧ 0xfa0000 ≤ 0xfa2660 := by
  repeat' constructor <;> decide

/-- At entry or under the 128-byte spill frame of the retry controller. -/
theorem ntt_sp (sp : Nat) (h : sp = 0xfa0000 ∨ sp = 0xfa0000 - 128) :
    0xf80000 + 16 ≤ sp ∧ sp ≤ 0xfa0000 ∧ sp % 16 = 0 ∧ 0xf9fec0 + 16 ≤ sp := by
  omega

theorem data_room (im : Image) (h : im.data.length ≤ 383392) :
    0xfa2660 ≤ dataBase im := by
  unfold dataBase MEMORY_BYTES
  omega

theorem retry_room {i j : Nat} (h : i < j) (hj : j ≤ 26) :
    retry i % 8 = 0 ∧ retry i + 512 * 64 ≤ retry i + 0x8000 ∧
    retry i + 0x8000 + 992 * 64 ≤ retry i + 0x18000 ∧
    retry i + 0x18000 + 512 * 64 + 4096 ≤ retry j ∧ retry j ≤ 0xeda000 := by
  unfold retry
  omega

def fresh : Nat → Nat
  | 0 => 19866 + 7982140 + 8190039 + 89263789 + 512 * 512
  | 1 => 42547 + 36580444 + 19048849 + 143575874 + 512 * 992
  | 2 => 19056 + 7345530 + 8154124 + 89263788 + 512 * 512
  | _ => 22431 + 10174664 + 7119941 + 63670656 + 512 * 412
def hit : Nat → Nat
  | 0 => 19866 + 7982140 + 8190422 + 181159 + 512
  | 1 => 42547 + 36580444 + 19049250 + 150426 + 512
  | 2 => 19056 + 7345530 + 8154507 + 181158 + 512
  | _ => 0
def lists : Nat → Nat
  | 0 => 322 * 85606 + 16506008 + 2000000 + 130
  | 1 => 322 * 90146 + 17267000 + 2000000 + 130
  | 2 => 322 * 86164 + 16679456 + 2000000 + 130
  | _ => (130 + 512 + 14 * 32) * 111744 + 58709136 + 10000000

def treeFrame (l : Nat) (cached : Bool) : List (Nat × Nat) :=
  [(0x1000,0x1060), (0x3600,0x38d0), (0x40000,0x100000), (0xf9fec0,0xfa0000),
   if l = 3 then (0x100000,cacheEnd) else (activeBase l,activeBase (l+1))] ++
    if cached then [(0x3c000,0x3c210)] else []

def treePost (l : Nat) (cached : Bool) (s t : MachineState) (cycles : Nat) : Prop :=
  t.getReg .x2 = s.getReg .x2 ∧ cycles ≤ (if cached then hit l else fresh l) ∧
  ∀ a : Word, (∀ p ∈ treeFrame l cached, a.toNat < p.1 ∨ p.2 ≤ a.toNat) →
    t.getMem a = s.getMem a

def layer (l : Nat) := max (fresh l + lists l) (hit l)
def once := layer 3 + 1000000 + 130 + 51
def offers := mTop 0 + mTop 1 + mTop 2 + mTop 4
def few := max (232499940 + 32320820) (max (241584120 + 36126996) (242772984 + 44415636))
def attempt := layer 2 + layer 1 + layer 0 + few + offers * (130 + 104) + 4 * 14 * 13000 + 3000000
def fuel := M_FTS
def trial := 250

theorem sg_prices : once = 272708913 ∧ offers = 4808321 ∧
    attempt = 1967371778 ∧ 8 + 130 + 22 + 70 + 15 + 2 ≤ trial := by
  repeat' constructor <;> decide

theorem envelope : once + 26 * attempt + fuel * trial + 5654254345 = CYCLE_LIMIT := by
  rw [sg_prices.1, sg_prices.2.2.1]
  decide

theorem sg_sum {startup tries trials n m : Nat}
    (hs : startup ≤ once) (hn : n ≤ 26) (hm : m ≤ fuel)
    (ht : tries ≤ n * attempt) (hd : trials ≤ m * trial) :
    startup + tries + trials < CYCLE_LIMIT := by
  have ht' := ht.trans (Nat.mul_le_mul_right attempt hn)
  have hd' := hd.trans (Nat.mul_le_mul_right trial hm)
  have := envelope
  omega

end ShrincsGolfCandidate.S2769.Machine.SFit
