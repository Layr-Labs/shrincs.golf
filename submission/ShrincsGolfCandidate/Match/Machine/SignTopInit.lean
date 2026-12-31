import ShrincsGolfCandidate.Match.Machine.SgCache
set_option debug.skipKernelTC true
namespace ShrincsGolfCandidate.S2769.Machine.Survive.Begin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795.Machine.RodInit (prf_lo prf_hi)
open ShrincsGolfCandidate.S2769.Scheme
open Starts (Parts)
open StrideRun
open ShrincsGolfCandidate.S54 (seedOf)
set_option maxRecDepth 8000
set_option maxHeartbeats 800000
def copy4Plus : List (BitVec 32) := [
  0x00010bb7#32, 0x040b8c13#32, 0x00018cb7#32, 0x100c8c93#32, 0x00019d37#32,
  0x02000293#32, 0xff828293#32, 0x0302b303#32, 0x005b0533#32, 0x00653c23#32,
  0xfe0298e3#32, 0x020b3c23#32, 0x00008067#32]
shrincs_block c4PreBlock := symRun {} (copy4Plus.take 6) 0x42b0#64 6
shrincs_block c4LoopBlock := symRun {} ((copy4Plus.drop 6).take 5) 0x42c8#64 5
shrincs_block c4PostBlock := symRun {} (copy4Plus.drop 11) 0x42dc#64 2
theorem copy4Plus_run {im : Image} (hc : CodeAt im 0x42b0 copy4Plus) {s : MachineState} {ret : Word}
    (hp : s.pc = 0x42b0#64) (h22 : s.getReg .x22 = 0x1000#64) (h1 : s.getReg .x1 = ret) :
    ∃ t, Steps im s 28 28 t ∧ t.pc = (ret &&& ~~~1#64) ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x10 = 0x1000#64 ∧
      t.getReg .x23 = 0x10000#64 ∧ t.getReg .x24 = 0x10040#64 ∧
      t.getReg .x25 = 0x18100#64 ∧ t.getReg .x26 = 0x19000#64 ∧
      t.getMem 0x1018#64 = s.getMem 0x30#64 ∧ t.getMem 0x1020#64 = s.getMem 0x38#64 ∧
      t.getMem 0x1028#64 = s.getMem 0x40#64 ∧ t.getMem 0x1030#64 = s.getMem 0x48#64 ∧
      t.getMem 0x1038#64 = 0#64 ∧
      RegsPreserved [.x5, .x6, .x10, .x23, .x24, .x25, .x26] s t ∧
      MemEqOutside [(0x1018, 0x1040)] s t := by
  have cPre : CodeAt im 0x42b0 (copy4Plus.take 6) := CodeAt.sub hc 0 6 (by decide)
  have cLoop : CodeAt im 0x42c8 ((copy4Plus.drop 6).take 5) := CodeAt.sub hc 6 5 (by decide)
  have cPost : CodeAt im 0x42dc (copy4Plus.drop 11) := by
    have h := CodeAt.sub hc 11 2 (by decide)
    rwa [show (copy4Plus.drop 11).take 2 = copy4Plus.drop 11 by decide] at h
  let u0 := c4PreBlock.res.toState s
  have s0 : Steps im s 6 6 u0 := symRun_sound c4PreBlock cPre s hp trivial
  have r0 : RegsPreserved [.x5, .x23, .x24, .x25, .x26] s u0 := SymState.regsPreserved rfl s _
  have m0 : ∀ a, u0.getMem a = s.getMem a := fun _ => rfl
  have step (k : Nat) (hk : k = 24 ∨ k = 16 ∨ k = 8 ∨ k = 0) (v : MachineState)
      (vp : v.pc = 0x42c8#64) (v5 : v.getReg .x5 = BitVec.ofNat 64 (k + 8))
      (v22 : v.getReg .x22 = 0x1000#64) :
      let w := c4LoopBlock.res.toState v
      Steps im v 5 5 w ∧ w.pc = (if k = 0 then 0x42dc#64 else 0x42c8#64) ∧
      w.getReg .x5 = BitVec.ofNat 64 k ∧ w.getReg .x10 = BitVec.ofNat 64 (0x1000 + k) ∧
      RegsPreserved [.x5, .x6, .x10] v w ∧
      w.getMem (BitVec.ofNat 64 (0x1018 + k)) = v.getMem (BitVec.ofNat 64 (0x30 + k)) ∧
      ∀ a, a ≠ BitVec.ofNat 64 (0x1018 + k) → w.getMem a = v.getMem a := by
    intro w
    have h5' : v.getReg .x5 + 0xfffffffffffffff8#64 = BitVec.ofNat 64 k := by
      rw [v5]; rcases hk with rfl | rfl | rfl | rfl <;> decide
    have hld : v.getReg .x5 + 40#64 = BitVec.ofNat 64 (0x30 + k) := by
      rw [v5]; rcases hk with rfl | rfl | rfl | rfl <;> decide
    have hst : v.getReg .x22 + v.getReg .x5 + 16#64 = BitVec.ofNat 64 (0x1018 + k) := by
      rw [v22, v5]; rcases hk with rfl | rfl | rfl | rfl <;> decide
    have h10 : v.getReg .x22 + (v.getReg .x5 + 0xfffffffffffffff8#64) = BitVec.ofNat 64 (0x1000 + k) := by
      rw [v22, h5']; rcases hk with rfl | rfl | rfl | rfl <;> decide
    have hob : c4LoopBlock.res.obligs v := by
      simp only [Result.obligs, c4LoopBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hld, hst]
      rcases hk with rfl | rfl | rfl | rfl <;> decide
    have sw : Steps im v 5 5 w := symRun_sound c4LoopBlock cLoop v vp hob
    refine ⟨sw, ?_, ?_, ?_, SymState.regsPreserved rfl v _, ?_, ?_⟩
    · simp only [w, Result.toState_pc, c4LoopBlock.res, E.eval, BinOp.eval, CmpOp.eval, h5']
      rcases hk with rfl | rfl | rfl | rfl <;> decide
    · simp only [w, Result.toState_getReg, c4LoopBlock.res, RegFile.get, E.eval, BinOp.eval, h5']
    · simp only [w, Result.toState_getReg, c4LoopBlock.res, RegFile.get, E.eval, BinOp.eval, v22, v5]
      rcases hk with rfl | rfl | rfl | rfl <;> decide
    · simp only [w, Result.toState_getMem, c4LoopBlock.res, memEval, Addr.eval, E.eval, BinOp.eval, hld, hst, ite_true]
    · intro a ha
      simp only [w, Result.toState_getMem, c4LoopBlock.res, memEval, Addr.eval, E.eval, BinOp.eval, hst, if_neg ha]
  have u0_22 : u0.getReg .x22 = 0x1000#64 := (r0 .x22 (by decide)).trans h22
  obtain ⟨s1, p1, u1_5, _, r1, w1, m1⟩ := step 24 (Or.inl rfl) u0 rfl rfl u0_22
  let u1 := c4LoopBlock.res.toState u0
  have u1_22 : u1.getReg .x22 = 0x1000#64 := (r1 .x22 (by decide)).trans u0_22
  obtain ⟨s2, p2, u2_5, _, r2, w2, m2⟩ := step 16 (Or.inr (Or.inl rfl)) u1 p1 u1_5 u1_22
  let u2 := c4LoopBlock.res.toState u1
  have u2_22 : u2.getReg .x22 = 0x1000#64 := (r2 .x22 (by decide)).trans u1_22
  obtain ⟨s3, p3, u3_5, _, r3, w3, m3⟩ := step 8 (Or.inr (Or.inr (Or.inl rfl))) u2 p2 u2_5 u2_22
  let u3 := c4LoopBlock.res.toState u2
  have u3_22 : u3.getReg .x22 = 0x1000#64 := (r3 .x22 (by decide)).trans u2_22
  obtain ⟨s4, p4, u4_5, u4_10, r4, w4, m4⟩ := step 0 (Or.inr (Or.inr (Or.inr rfl))) u3 p3 u3_5 u3_22
  let u4 := c4LoopBlock.res.toState u3
  have u4_22 : u4.getReg .x22 = 0x1000#64 := (r4 .x22 (by decide)).trans u3_22
  have hobP : c4PostBlock.res.obligs u4 := by
    simp only [Result.obligs, c4PostBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, u4_22]; decide
  let t := c4PostBlock.res.toState u4
  have s5 : Steps im u4 2 2 t := symRun_sound c4PostBlock cPost u4 p4 hobP
  have r5 : RegsPreserved [] u4 t := SymState.regsPreserved rfl u4 _
  have rAllU4 : RegsPreserved [.x5, .x6, .x10, .x23, .x24, .x25, .x26] s u4 := by
    intro reg hreg
    have ha : reg ∉ ([.x5, .x23, .x24, .x25, .x26] : List Reg) := by
      intro h; simp at h; rcases h with rfl | rfl | rfl | rfl | rfl <;> exact hreg (by decide)
    have hb : reg ∉ ([.x5, .x6, .x10] : List Reg) := by
      intro h; simp at h; rcases h with rfl | rfl | rfl <;> exact hreg (by decide)
    exact (r4 reg hb).trans ((r3 reg hb).trans ((r2 reg hb).trans ((r1 reg hb).trans (r0 reg ha))))
  have rAll : RegsPreserved [.x5, .x6, .x10, .x23, .x24, .x25, .x26] s t :=
    fun reg hreg => (r5 reg List.not_mem_nil).trans (rAllU4 reg hreg)
  have rLoop : RegsPreserved [.x5, .x6, .x10] u0 t :=
    fun reg hreg => (r5 reg List.not_mem_nil).trans ((r4 reg hreg).trans ((r3 reg hreg).trans ((r2 reg hreg).trans (r1 reg hreg))))
  have mt : ∀ a, a ≠ 0x1038#64 → t.getMem a = u4.getMem a := fun a ha => by
    simp only [t, Result.toState_getMem, c4PostBlock.res, memEval, Addr.eval, E.eval, u4_22]
    change (if a = 0x1038#64 then 0#64 else u4.getMem a) = u4.getMem a
    rw [if_neg ha]
  have mt38 : t.getMem 0x1038#64 = 0#64 := by
    simp only [t, Result.toState_getMem, c4PostBlock.res, memEval, Addr.eval, E.eval, u4_22]; rfl
  have u4_1 : u4.getReg .x1 = ret := (rAllU4 .x1 (by decide)).trans h1
  refine ⟨t, ((((s0.trans s1).trans s2).trans s3).trans s4).trans s5, ?_,
    (r5 .x5 List.not_mem_nil).trans u4_5, (r5 .x10 List.not_mem_nil).trans u4_10,
    (rLoop .x23 (by decide)).trans rfl, (rLoop .x24 (by decide)).trans rfl,
    (rLoop .x25 (by decide)).trans rfl, (rLoop .x26 (by decide)).trans rfl,
    ?_, ?_, ?_, ?_, mt38, rAll, ?_⟩
  · simp only [t, Result.toState_pc, c4PostBlock.res, E.eval, BinOp.eval, u4_1]; rfl
  · rw [mt _ (by decide), w4, m3 _ (by decide), m2 _ (by decide), m1 _ (by decide), m0]
  · rw [mt _ (by decide), m4 _ (by decide), w3, m2 _ (by decide), m1 _ (by decide), m0]
  · rw [mt _ (by decide), m4 _ (by decide), m3 _ (by decide), w2, m1 _ (by decide), m0]
  · rw [mt _ (by decide), m4 _ (by decide), m3 _ (by decide), m2 _ (by decide), w1, m0]
  · intro a ha
    have hout := ha _ (List.mem_singleton.2 rfl)
    have hne : ∀ c : Word, 0x1018 ≤ c.toNat → c.toNat < 0x1040 → a ≠ c := by
      rintro c hc1 hc2 rfl; omega
    rw [mt a (hne _ (by decide) (by decide)),
      m4 a (hne _ (by decide) (by decide)), m3 a (hne _ (by decide) (by decide)),
      m2 a (hne _ (by decide) (by decide)), m1 a (hne _ (by decide) (by decide)), m0]
def packet : List (BitVec 32) := [
  0x00001b37#32,0x00200313#32,0x006b3023#32,0x00003303#32,0x006b3423#32,
  0x00803303#32,0x006b3823#32,0x138000ef#32,0x04000593#32,0x040b0613#32]
def prepHoleB : List (BitVec 32) := [
  0x00000737#32, 0x10170713#32, 0x03f00693#32, 0x000012b7#32, 0x0e02b803#32,
  0x9f0fd0ef#32, 0x00060693#32, 0x00040537#32, 0x00050593#32, 0x2640006f#32]
section
open ShrincsGolfCandidate.S54
/-- Both callers finish the same reduction. Only x7 carries the link. -/
def reduce45 : List (BitVec 32) := [
  0x006484b3#32, 0xfd343313#32, 0x00134313#32, 0x00648333#32, 0x01b35313#32,
  0x40600333#32, 0x02d37313#32, 0x00640433#32, 0x00643333#32, 0x006484b3#32,
  0x02549493#32, 0x0254d493#32, 0x00038067#32]
def samplerCore : List (BitVec 32) := [
  0x01063403#32, 0x01863483#32, 0x02e00293#32, 0x020003ef#32, 0x00140913#32, 0x00193313#32,
  0x006489b3#32, 0x00063403#32, 0x00863483#32, 0x02d00293#32, 0x0a038393#32, 0x01b4d313#32,
  0x02549493#32, 0x0254d493#32, 0x02530333#32, 0x00640433#32, 0x00643333#32, 0x006484b3#32,
  0x00540333#32, 0x00533333#32, 0x00648333#32, 0x01b35313#32, 0x02530333#32, 0x1380006f#32]
def samplerCode12 := samplerCore ++ (prepHoleB ++ ShrincsGolfCandidate.S2769.Machine.BootPack.rbCode)
shrincs_block reduceBlock := symRun {} reduce45 0x4300#64 13
shrincs_block hiPreBlock := symRun {} (samplerCore.take 4) 0x4188#64 4
shrincs_block hiPostBlock := symRun {} ((samplerCore.drop 4).take 7) 0x4198#64 7
shrincs_block stepHalfBlock := symRun {} (samplerCore.drop 11) 0x41b4#64 13
shrincs_block redTailBlock := symRun {} (reduce45.drop 7) 0x431c#64 6
private theorem carry_eq (x y : Word) :
    (x+y).toNat + 2^64 * (carry x y).toNat = x.toNat + y.toNat ∧
    (carry x y).toNat ≤ 1 := by
  have := x.isLt
  have := y.isLt
  simp only [carry, BitVec.ult, decide_eq_true_eq, BitVec.toNat_add]
  split <;> simp only [BitVec.reduceToNat] <;> omega
structure Reply12 (s : MachineState) (x : BitVec 256) : Prop extends Answer s x where
  ptr : s.getReg .x12 = 0x1040#64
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
private theorem corr_mul_eq (x y : Word) (k : Nat) (hk : k = 45 ∨ k = 46)
    (hy : y.toNat < 2 ^ 28 - 1) :
    (((y + if (x + BitVec.ofNat 64 k).ult (BitVec.ofNat 64 k) then 1#64 else 0#64) >>> 27) * BitVec.ofNat 64 k) =
      correction x y k := by
  have hx := x.isLt
  have hb : (if (x + BitVec.ofNat 64 k).ult (BitVec.ofNat 64 k) then (1#64 : Word) else 0#64) =
      (if x.ult (BitVec.ofNat 64 (2 ^ 64 - k)) then (1#64 : Word) else 0#64) ^^^ 1#64 := by
    simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    rcases hk with rfl | rfl <;> split_ifs <;> first | rfl | omega
  unfold correction
  dsimp only
  rw [hb]
  set q := (y + ((if x.ult (BitVec.ofNat 64 (2 ^ 64 - k)) then (1#64 : Word) else 0#64) ^^^ 1#64)) >>> 27
  change q * BitVec.ofNat 64 k = ((0 : Word) - q) &&& BitVec.ofNat 64 k
  have hq : q.toNat ≤ 1 := by
    simp only [q, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add]
    split_ifs <;> simp only [BitVec.reduceXOr, BitVec.reduceToNat] <;> omega
  have hq01 : q = 0#64 ∨ q = 1#64 := by
    rcases (show q.toNat = 0 ∨ q.toNat = 1 by omega) with h | h
    · left; exact BitVec.eq_of_toNat_eq h
    · right; exact BitVec.eq_of_toNat_eq h
  rcases hq01 with hq0 | hq0 <;> rw [hq0] <;> rcases hk with rfl | rfl <;> rfl
private theorem half_step_run {im : Image} (cStep : CodeAt im 0x41b4 (samplerCore.drop 11))
    (cTail : CodeAt im 0x431c (reduce45.drop 7)) {s : MachineState} {a b ret : Word} {k : Nat}
    (hk : k = 45 ∨ k = 46) (hp : s.pc = 0x41b4#64)
    (h5 : s.getReg .x5 = BitVec.ofNat 64 k) (h7 : s.getReg .x7 = ret)
    (h8 : s.getReg .x8 = a) (h9 : s.getReg .x9 = b) :
    ∃ t, Steps im s 19 25 t ∧ t.pc = (ret &&& ~~~1#64) ∧
      t.getReg .x8 = (half a b k).1 ∧ t.getReg .x9 = (half a b k).2 ∧
      RegsPreserved [.x6, .x8, .x9] s t ∧ ∀ q, t.getMem q = s.getMem q := by
  let u := stepHalfBlock.res.toState s
  have su : Steps im s 13 19 u := symRun_sound stepHalfBlock cStep s hp trivial
  let t := redTailBlock.res.toState u
  have ut : Steps im u 6 6 t := symRun_sound redTailBlock cTail u rfl trivial
  have hret : u.getReg .x7 = ret := (SymState.regsPreserved (clob := [.x6, .x8, .x9]) rfl s _ .x7 (by decide)).trans h7
  let z := (b >>> 27) * BitVec.ofNat 64 k
  let y' := ((b <<< 37) >>> 37) + carry a z
  have hy' : y'.toNat < 2 ^ 28 - 1 := by
    have hc : (carry a z).toNat ≤ 1 := (carry_eq a z).2
    have hlo : ((b <<< 37) >>> 37).toNat = b.toNat % 2 ^ 27 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
      have := b.isLt
      simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
      omega
    simp only [y', BitVec.toNat_add, hlo]; omega
  have hcorr := corr_mul_eq (a + z) y' k hk hy'
  have hu6 : u.getReg .x6 = correction (a + z) y' k := by
    rw [← hcorr]
    simp only [u, Result.toState_getReg, stepHalfBlock.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval,
      h5, h8, h9, z, y', carry]
    rfl
  have hu8 : u.getReg .x8 = a + z := by
    simp only [u, Result.toState_getReg, stepHalfBlock.res, RegFile.get, E.eval, BinOp.eval, h5, h8, h9, z]; rfl
  have hu9 : u.getReg .x9 = y' := by
    simp only [u, Result.toState_getReg, stepHalfBlock.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval,
      h5, h8, h9, z, y', carry]; rfl
  refine ⟨t, su.trans ut, ?_, ?_, ?_, ?_, fun _ => rfl⟩
  · simp only [t, Result.toState_pc, redTailBlock.res, E.eval, BinOp.eval, hret]; rfl
  · simp only [t, Result.toState_getReg, redTailBlock.res, RegFile.get, E.eval, BinOp.eval, hu6, hu8]
    rfl
  · simp only [t, Result.toState_getReg, redTailBlock.res, RegFile.get, E.eval, BinOp.eval, CmpOp.eval, hu6, hu8, hu9]
    rfl
  · exact (SymState.regsPreserved (clob := [.x6, .x8, .x9]) rfl s _).trans
      (SymState.regsPreserved (clob := [.x6, .x8, .x9]) rfl u _) (fun _ h => h) (fun _ h => h)
theorem sampler_run12 {im : Image} (shared : CodeAt im 0x4300 reduce45) (code : CodeAt im 0x4188 samplerCode12)
    (s : MachineState) (hp : s.pc = 0x4188) (x : BitVec 256) (hx : Reply12 s x) :
    ∃ t, Steps im s 49 61 t ∧ t.pc = 0x4238 ∧ Holds t (seedOf x) 0 ∧
      RegsPreserved [.x5,.x6,.x7,.x8,.x9,.x18,.x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have cCore : CodeAt im 0x4188 samplerCore := (Fold91.split_code code).1
  have cPre : CodeAt im 0x4188 (samplerCore.take 4) := CodeAt.sub cCore 0 4 (by decide)
  have cPost : CodeAt im 0x4198 ((samplerCore.drop 4).take 7) := CodeAt.sub cCore 4 7 (by decide)
  have cStep : CodeAt im 0x41b4 (samplerCore.drop 11) := by
    have := CodeAt.sub cCore 11 13 (by decide)
    rwa [show (samplerCore.drop 11).take 13 = samplerCore.drop 11 by decide] at this
  have cTail : CodeAt im 0x431c (reduce45.drop 7) := by
    have := CodeAt.sub shared 7 6 (by decide)
    rwa [show (reduce45.drop 7).take 6 = reduce45.drop 7 by decide] at this
  have ho1 : hiPreBlock.res.obligs s := by
    simp only [Result.obligs, hiPreBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hx.ptr]; decide
  let u1 := hiPreBlock.res.toState s
  have su1 : Steps im s 4 4 u1 := symRun_sound hiPreBlock cPre s hp ho1
  have ku1 : RegsPreserved [.x5,.x7,.x8,.x9] s u1 := SymState.regsPreserved rfl s _
  obtain ⟨u2, su2, pu2, u2_8, u2_9, ku2, mu2⟩ := half_step_run cStep cTail (k := 46) (Or.inr rfl)
    (s := u1) (a := s.getMem (s.getReg .x12 + 16)) (b := s.getMem (s.getReg .x12 + 24)) (ret := 0x4198#64)
    rfl rfl rfl
    (by simp only [u1, Result.toState_getReg, hiPreBlock.res, RegFile.get, E.eval, BinOp.eval]; rfl)
    (by simp only [u1, Result.toState_getReg, hiPreBlock.res, RegFile.get, E.eval, BinOp.eval]; rfl)
  have pu2' : u2.pc = 0x4198#64 := pu2.trans (by decide)
  have u2_12 : u2.getReg .x12 = 0x1040#64 := (ku2 _ (by decide)).trans ((ku1 _ (by decide)).trans hx.ptr)
  have u2_7 : u2.getReg .x7 = 0x4198#64 := (ku2 _ (by decide)).trans rfl
  have ho2 : hiPostBlock.res.obligs u2 := by
    simp only [Result.obligs, hiPostBlock.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, u2_12]; decide
  let u3 := hiPostBlock.res.toState u2
  have su3 : Steps im u2 7 7 u3 := symRun_sound hiPostBlock cPost u2 pu2' ho2
  have ku3 : RegsPreserved [.x5,.x6,.x7,.x8,.x9,.x18,.x19] u2 u3 := SymState.regsPreserved rfl u2 _
  have mu2' : ∀ q, u2.getMem q = s.getMem q := fun q => (mu2 q).trans rfl
  obtain ⟨t, st, pt, t8, t9, kt, mt⟩ := half_step_run cStep cTail (k := 45) (Or.inl rfl)
    (s := u3) (a := s.getMem (s.getReg .x12)) (b := s.getMem (s.getReg .x12 + 8)) (ret := 0x4238#64)
    rfl rfl
    (by simp only [u3, Result.toState_getReg, hiPostBlock.res, RegFile.get, E.eval, BinOp.eval, u2_7]; decide)
    (by simp only [u3, Result.toState_getReg, hiPostBlock.res, RegFile.get, E.eval, mu2', u2_12, hx.ptr])
    (by simp only [u3, Result.toState_getReg, hiPostBlock.res, RegFile.get, E.eval, BinOp.eval, mu2', u2_12, hx.ptr]; rfl)
  have t18 : t.getReg .x18 = (half (s.getMem (s.getReg .x12 + 16)) (s.getMem (s.getReg .x12 + 24)) 46).1 + 1 := by
    rw [kt _ (by decide)]
    simp only [u3, Result.toState_getReg, hiPostBlock.res, RegFile.get, E.eval, BinOp.eval, u2_8]; rfl
  have t19 : t.getReg .x19 = (half (s.getMem (s.getReg .x12 + 16)) (s.getMem (s.getReg .x12 + 24)) 46).2 +
      carry (half (s.getMem (s.getReg .x12 + 16)) (s.getMem (s.getReg .x12 + 24)) 46).1 1 := by
    rw [kt _ (by decide)]
    simp only [u3, Result.toState_getReg, hiPostBlock.res, RegFile.get, E.eval, BinOp.eval, u2_8, u2_9, carry]; rfl
  refine ⟨t, ((su1.trans su2).trans su3).trans st, pt.trans (by decide), ?_, ?_, fun q => (mt q).trans (mu2' q)⟩
  · unfold Holds
    rw [t8, t9, t18, t19]
    apply seed_eq x (s.getMem (s.getReg .x12)) (s.getMem (s.getReg .x12 + 8))
      (s.getMem (s.getReg .x12 + 16)) (s.getMem (s.getReg .x12 + 24))
    · rw [hx.ptr, hx.w0, show 0x1040#64 + 8 = 0x1048#64 by rfl, hx.w1]
      simp only [value, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
    · rw [hx.ptr, show 0x1040#64 + 16 = 0x1050#64 by rfl,
        show 0x1040#64 + 24 = 0x1058#64 by rfl, hx.w2, hx.w3]
      have := x.isLt
      simp only [value, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]; omega
  · intro q hq
    exact (kt q (by intro h; simp at h; rcases h with rfl | rfl | rfl <;> exact hq (by decide))).trans
      ((ku3 q hq).trans ((ku2 q (by intro h; simp at h; rcases h with rfl | rfl | rfl <;> exact hq (by decide))).trans
        (ku1 q (by intro h; simp at h; rcases h with rfl | rfl | rfl | rfl <;> exact hq (by decide)))))
end
def ask : List (BitVec 32) := [0x00000073#32]
def code := packet ++ (ask ++ samplerCode12)
shrincs_block packetPreBlock := symRun { noAlias := true } (packet.take 8) 0x415c#64 8
shrincs_block packetPostBlock := symRun {} (packet.drop 8) 0x417c#64 2
variable {im : Image} {p : Parts} {pc : Word} {s : MachineState}
    {sk : SecretKey} {msg : Message} {top : Scheme.Top}
def privateFrame := [(0x1000,0x1060)]
structure Prepared (s : MachineState) (sk : SecretKey) (msg : Message) : Prop where
  x5 : s.getReg .x5 = 0
  x10 : s.getReg .x10 = 0x1000
  x11 : s.getReg .x11 = 64
  x12 : s.getReg .x12 = 0x1040
  x22 : s.getReg .x22 = 0x1000
  x23 : s.getReg .x23 = 0x10000
  x24 : s.getReg .x24 = 0x10040
  x25 : s.getReg .x25 = 0x18100
  x26 : s.getReg .x26 = 0x19000
  query : hashInput s = wirePrfMsg (skPrfOf sk) msg
  msgAt : Suffix s msg
theorem prepare (hC4 : CodeAt im 0x42b0 copy4Plus) (fixed : pc = 0x415c)
    (hc : CodeAt im pc packet) (hp : s.pc = pc) (inp : p.Inputs s sk msg) :
    ∃ t, Steps im s 38 38 t ∧ t.pc = pc+40 ∧ Prepared t sk msg ∧
      t.getReg .x2 = s.getReg .x2 ∧ MemEqOutside privateFrame s t := by
  subst pc
  have cPre : CodeAt im 0x415c (packet.take 8) := CodeAt.sub hc 0 8 (by decide)
  have cPost : CodeAt im 0x417c (packet.drop 8) := by
    have h := CodeAt.sub hc 8 2 (by decide)
    rwa [show (packet.drop 8).take 2 = packet.drop 8 by decide] at h
  let u1 := packetPreBlock.res.toState s
  have s1 : Steps im s 8 8 u1 := symRun_sound packetPreBlock cPre s hp (by
    simp only [Result.obligs, packetPreBlock.res, Oblig.all])
  have fr1 : MemEqOutside [(0x1000, 0x1018)] s u1 := SymState.memEqOutside _ _ fun kv hkv a ha => by
    have out := ha _ (List.mem_singleton.2 rfl)
    simp only [packetPreBlock.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;> rintro rfl <;> simp [Addr.eval] at out
  obtain ⟨u2, s2, p2, u2_5, u2_10, u2_23, u2_24, u2_25, u2_26, m18, m20, m28, m30, m38, r2, fr2⟩ :=
    copy4Plus_run hC4 (s := u1) (ret := 0x417c#64) rfl rfl rfl
  have p2' : u2.pc = 0x417c#64 := p2.trans (by decide)
  let t := packetPostBlock.res.toState u2
  have s3 : Steps im u2 2 2 t := symRun_sound packetPostBlock cPost u2 p2' trivial
  have r3 : RegsPreserved [.x11, .x12] u2 t := SymState.regsPreserved rfl u2 _
  have mt : ∀ a, t.getMem a = u2.getMem a := fun _ => rfl
  have u2_22 : u2.getReg .x22 = 0x1000#64 := (r2 .x22 (by decide)).trans rfl
  have tail : Suffix t msg := by
    refine ⟨?_, (mt _).trans m38⟩
    intro i hi
    interval_cases i
    · exact (mt _).trans (m18.trans ((fr1 _ (by decide)).trans (inp.2.2.1 0 (by decide))))
    · exact (mt _).trans (m20.trans ((fr1 _ (by decide)).trans (inp.2.2.1 1 (by decide))))
    · exact (mt _).trans (m28.trans ((fr1 _ (by decide)).trans (inp.2.2.1 2 (by decide))))
    · exact (mt _).trans (m30.trans ((fr1 _ (by decide)).trans (inp.2.2.1 3 (by decide))))
  have t5 : t.getReg .x5 = 0#64 := (r3 .x5 (by decide)).trans u2_5
  have t10 : t.getReg .x10 = 0x1000#64 := (r3 .x10 (by decide)).trans u2_10
  have t11 : t.getReg .x11 = 64#64 := rfl
  have t12 : t.getReg .x12 = 0x1040#64 := by
    simp only [t, Result.toState_getReg, packetPostBlock.res, RegFile.get, E.eval, BinOp.eval, u2_22]; rfl
  refine ⟨t, (s1.trans s2).trans s3, rfl,
    ⟨t5, t10, t11, t12, (r3 .x22 (by decide)).trans u2_22,
      (r3 .x23 (by decide)).trans u2_23, (r3 .x24 (by decide)).trans u2_24,
      (r3 .x25 (by decide)).trans u2_25, (r3 .x26 (by decide)).trans u2_26, ?_, tail⟩,
    (r3 .x2 (by decide)).trans ((r2 .x2 (by decide)).trans rfl), ?_⟩
  · unfold wirePrfMsg
    apply hashInput_eq_mkQuery t 0x1000 1 le_rfl _ t10 t11 (by decide) (by decide)
    intro i hi
    have le : i < 8 := hi
    interval_cases i
    · exact (mt _).trans ((fr2 _ (by decide)).trans rfl)
    · exact (mt _).trans ((fr2 _ (by decide)).trans ((inp.2.1 0 (by decide)).trans (prf_lo sk)))
    · exact (mt _).trans ((fr2 _ (by decide)).trans ((inp.2.1 1 (by decide)).trans (prf_hi sk)))
    · exact tail.1 0 (by decide)
    · exact tail.1 1 (by decide)
    · exact tail.1 2 (by decide)
    · exact tail.1 3 (by decide)
    · exact tail.2
  · intro a ha
    have out := ha _ (List.mem_singleton.2 rfl)
    exact (mt a).trans ((fr2 a (by simp; omega)).trans (fr1 a (by simp; omega)))
theorem sample (shared : CodeAt im 0x4300 reduce45) (fixed : pc = 0x4184) (hc : CodeAt im pc (ask ++ samplerCode12)) (hp : s.pc = pc)
    (pre : Prepared s sk msg) :
    SimRun im s (hQuery (wirePrfMsg (skPrfOf sk) msg)) 50 fun t x c =>
      t.pc = pc+180 ∧ Holds t (seedOf x) 0 ∧ Suffix t msg ∧
      t.getReg .x22 = 0x1000 ∧ t.getReg .x2 = s.getReg .x2 ∧
      t.getReg .x23 = 0x10000 ∧ t.getReg .x24 = 0x10040 ∧
      t.getReg .x25 = 0x18100 ∧ t.getReg .x26 = 0x19000 ∧
      MemEqOutside privateFrame s t ∧ c = ⟨50,191,1,1⟩ := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  have hf : fetch im s = some (.base .ECALL) :=
    (CodeAt.fetch_at a 0 0x73#32 rfl s (hp.trans (BitVec.add_zero pc).symm)).trans decode_ecall
  have hv := hashArgumentsValid_of s _ _ 1 pre.x10 pre.x11 pre.x12 le_rfl
    (by decide) (by decide) (by decide) (by decide)
  refine (SimRun.of_hash hf pre.x5 hv pre.query).then_steps_var (M := 49) ?_
  rintro _ x _ ⟨rfl,rfl⟩ _
  have wr := writeHash_getMem_words s x
  rw [pre.x12] at wr
  have out : MemEqOutside [(0x1040,0x1060)] s (writeHash s x) := by
    intro q hq
    have off := hq _ (List.mem_singleton.2 rfl)
    apply writeHash_getMem_ne <;> rw [pre.x12] <;> rintro rfl <;> revert off <;> decide
  have pos : (writeHash s x).pc = pc+4 := by rw [writeHash_pc,hp]; rfl
  let u := writeHash s x
  have ans : Reply12 u x := ⟨⟨wr.1,wr.2.1,wr.2.2.1,wr.2.2.2⟩,(writeHash_getReg s x _).trans pre.x12⟩
  subst pc
  obtain ⟨t,run,last,salt,reg,mem⟩ := sampler_run12 shared b u pos x ans
  refine ⟨49,61,_,le_rfl,run,last,salt,?_,
    (reg _ (by decide)).trans ((writeHash_getReg s x _).trans pre.x22),
    (reg _ (by decide)).trans (writeHash_getReg s x .x2),
    (reg _ (by decide)).trans ((writeHash_getReg s x _).trans pre.x23),
    (reg _ (by decide)).trans ((writeHash_getReg s x _).trans pre.x24),
    (reg _ (by decide)).trans ((writeHash_getReg s x _).trans pre.x25),
    (reg _ (by decide)).trans ((writeHash_getReg s x _).trans pre.x26),?_,rfl⟩
  · refine ⟨fun i hi => (mem _).trans ((out _ ?_).trans (pre.msgAt.1 i hi)),
      (mem _).trans ((out _ (by decide)).trans pre.msgAt.2)⟩
    interval_cases i <;> decide
  · intro q hq
    exact (mem _).trans (out _ (by simp [privateFrame] at hq ⊢; omega))
structure First (p : Parts) (s : MachineState) (sk : SecretKey) (msg : Message)
    (top : Scheme.Top) (x : BitVec 256) : Prop extends Release.Ready p s sk msg top where
  salt : Holds s (seedOf x) 0
  suffixAt : Suffix s msg
  base : s.getReg .x22 = 0x1000
  x23 : s.getReg .x23 = 0x10000
  x24 : s.getReg .x24 = 0x10040
  x25 : s.getReg .x25 = 0x18100
  x26 : s.getReg .x26 = 0x19000
theorem salt0_run (shared : CodeAt p.image 0x4300 reduce45) (hC4 : CodeAt p.image 0x42b0 copy4Plus)
    (fixed : pc = 0x415c) (h : p.Fits) (hc : CodeAt p.image pc code)
    (hp : s.pc = pc) (r : Release.Ready p s sk msg top) :
    SimRun p.image s (hQuery (wirePrfMsg (skPrfOf sk) msg)) 88 fun t x c =>
      t.pc = pc+220 ∧ First p t sk msg top x ∧ c = ⟨88,229,1,1⟩ := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  obtain ⟨u,su,pos,pre,sp,fr⟩ := prepare hC4 fixed a hp r.inp
  refine (SimRun.steps_then su (sample shared (by rw [fixed]; rfl) b pos pre)).conseq le_rfl ?_
  rintro t x _ ⟨_,⟨last,salt,msgAt,base,stack,r23,r24,r25,r26,mem,rfl⟩,_,rfl⟩ _
  exact ⟨last.trans (BitVec.add_assoc pc 40 180),
    ⟨r.keep h (stack.trans sp) (fun q hq => (mem q (by simpa [privateFrame])).trans
      (fr q (by simpa [privateFrame]))),salt,msgAt,base,r23,r24,r25,r26⟩,rfl⟩
theorem linked (h : p.Fits) (children tail : List (BitVec 32))
    (rest : p.rest = children ++ (Release.code ++ (code ++ tail))) (d : BitVec 21)
    (dec : decodeInstruction p.stop = some (.base (.JAL .x0 d)))
    (target : 0x3424 + signExtend21 d = Release.entry children) :
    let base := Release.entry children
    Release.At p.image base ∧ CodeAt p.image 0x3964 children ∧
    CodeAt p.image (base+72) code ∧ CodeAt p.image (base+292) tail ∧
    p.image.byteSize = 12078 + 4*(children.length+tail.length) := by
  obtain ⟨rel,child,body⟩ := Release.linked h children (code ++ tail) rest d dec target
  obtain ⟨init,last⟩ := Fold91.split_code body
  refine ⟨rel,child,init,?_,?_⟩
  · change CodeAt p.image (Release.entry children+72+220) tail at last
    rw [BitVec.add_assoc] at last
    exact last
  · rw [Release.size h children (code ++ tail) rest,List.length_append,show code.length = 55 from rfl]
    omega
theorem first_run (shared : CodeAt p.image 0x4300 reduce45) (hC4 : CodeAt p.image 0x42b0 copy4Plus)
    (fixed : pc = 0x415c) (h : p.Fits) (hc : CodeAt p.image pc (code ++ trialCode))
    (hp : s.pc = pc) (r : Release.Ready p s sk msg top) :
    SimRun p.image s (do
      let x ← hQuery (wirePrfMsg (skPrfOf sk) msg)
      let y ← hQuery (wireHMsg (widen (saltAt (saltSeed x) 0)) msg)
      pure (x,y)) 97 fun t xy c =>
      t.pc = pc+256 ∧ First p t sk msg top xy.1 ∧ Answer t xy.2 ∧ c = ⟨97,367,2,2⟩ := by
  obtain ⟨a,b⟩ := Fold91.split_code hc
  refine ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.SimRun.bind_flat (m₂ := 9)
    (salt0_run shared hC4 fixed h a hp r) ?_
  rintro u x c ⟨pos,first,rfl⟩ _
  have dig := (trial_run b u pos first.base x 0 first.salt msg first.suffixAt).map (fun y => (x,y))
  rw [map_eq_bind_pure_comp] at dig
  refine dig.conseq le_rfl ?_
  rintro t _ k ⟨y,⟨rfl,last,ans,salt,suf,reg,fr⟩,rfl⟩ _
  refine ⟨last.trans (BitVec.add_assoc pc 220 36),
    ⟨first.toReady.keep h (reg _ (by decide)) ?_,salt,suf,(reg _ (by decide)).trans first.base,
      (reg _ (by decide)).trans first.x23, (reg _ (by decide)).trans first.x24,
      (reg _ (by decide)).trans first.x25, (reg _ (by decide)).trans first.x26⟩,ans,rfl⟩
  intro q hq
  apply fr
  simp [trialWrites]; omega
end ShrincsGolfCandidate.S2769.Machine.Survive.Begin
