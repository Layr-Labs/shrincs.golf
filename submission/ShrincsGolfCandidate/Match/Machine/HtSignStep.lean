-- Modified 2026-12-21 (Yukon, S5: unified Row/Winner/FreshRows/Store/Carry loop at 0x4a68..0x4d80; signer 21648 -> 20876 bytes; ours)
import ShrincsGolfCandidate.Match.Machine.SparsePad

namespace ShrincsGolfCandidate.S2769.Machine.HtS
open ShrincsGolf RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Machine.MemPreds
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

abbrev lfN (l lf : Nat) : Nat := 2 ^ (htHeight l - shallow l lf) + leafIdx l lf

def walk : Nat → List Bool → Nat
  | i, [] => i
  | i, b :: bs => walk (2 * i + b.toNat) bs
def Ends : Tr → List Bool → Bool
  | .tip _, bs => bs.isEmpty
  | .join _ _ _ _, [] => false
  | .join _ _ a c, b :: bs => Ends (if b then c else a) bs

theorem walk_div (bs : List Bool) : ∀ i, walk i bs / 2 ^ bs.length = i := by
  induction bs with
  | nil => intro i; simp [walk]
  | cons b bs ih =>
    intro i
    rw [walk, List.length_cons, Nat.pow_succ, ← Nat.div_div_eq_div_mul, ih]
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega

theorem xor_one (i : Nat) : (2 * i) ^^^ 1 = 2 * i + 1 ∧ (2 * i + 1) ^^^ 1 = 2 * i := by
  constructor
  · rw [Nat.xor_one_of_even (even_two_mul i)]
  · rw [Nat.xor_one_of_odd (odd_two_mul_add_one i)]; rfl

structure PathAt (s : MachineState) (heap : Word) (e : Nat) (n : Nat) (o : List Node × Nat) : Prop where
  len : o.1.length = n
  mer : ∀ x ∈ o.1, InMerkle x
  sib : ∀ j < n, NodeAt s (heap + BitVec.ofNat 64 (32 * (e / 2 ^ j ^^^ 1))) (o.1.getD j 0)
  non : s.getMem (heap + BitVec.ofNat 64 (32 * e + 24)) = BitVec.ofNat 64 o.2

theorem fit_val : ∀ {tr : Tr} {x : VT}, Fit tr x → InMerkle x.val
  | .tip _, .low _ _ _, h => h.1
  | .join _ _ _ _, .up _ _ _ _, h => h.1

theorem vt_val {s : MachineState} {heap : Word} {i : Nat} : ∀ {x : VT}, VTAt s heap x i → NodeAt s (heap + BitVec.ofNat 64 (32 * i)) x.val
  | .low _ _ _, h => h.1
  | .up _ _ _ _, h => h.1

theorem PathAt.snoc {s : MachineState} {heap : Word} {i : Nat} {b : Bool} {bs : List Bool} {o : List Node × Nat} {v : Node}
    (h : PathAt s heap (walk (2 * i + b.toNat) bs) bs.length o) (hv : NodeAt s (heap + BitVec.ofNat 64 (32 * (2 * i + (!b).toNat))) v) (hk : InMerkle v) :
    PathAt s heap (walk i (b :: bs)) (b :: bs).length (o.1 ++ [v], o.2) := by
  refine ⟨by simp [h.len], fun x hx => ?_, fun j hj => ?_, h.non⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact h.mer x hx
    · rw [List.mem_singleton.1 hx]; exact hk
  rw [List.length_cons] at hj
  rcases Nat.lt_or_ge j bs.length with hj' | hj'
  · rw [List.getD_append _ _ _ _ (by rw [h.len]; exact hj')]; exact h.sib j hj'
  · obtain rfl : j = bs.length := by omega
    rw [walk, walk_div, List.getD_append_right _ _ _ _ (by rw [h.len]), h.len, Nat.sub_self, List.getD_cons_zero]
    have := xor_one i
    cases b
    · rw [Bool.toNat_false, Nat.add_zero, this.1]; exact hv
    · rw [Bool.toNat_true, this.2]; exact hv

theorem path_at {s : MachineState} {heap : Word} : ∀ (x : VT) (tr : Tr) (i : Nat) (bs : List Bool), Fit tr x → Ends tr bs = true → VTAt s heap x i →
    PathAt s heap (walk i bs) bs.length (x.path bs)
  | .low v n _, .tip r, i, [], _, _, h => ⟨rfl, fun x hx => absurd hx List.not_mem_nil, fun j hj => absurd hj (Nat.not_lt_zero j), h.2⟩
  | .low v n _, .tip r, i, b :: bs, _, he, _ => by simp [Ends] at he
  | .low v n _, .join _ _ _ _, i, bs, hf, _, _ => hf.elim
  | .up v x y _, .tip r, i, bs, hf, _, _ => hf.elim
  | .up v x y _, .join _ _ a c, i, [], _, he, _ => by simp [Ends] at he
  | .up v x y _, .join _ _ a c, i, false :: bs, hf, he, h => PathAt.snoc (path_at x a (2 * i) bs hf.2.1 he h.2.1) (vt_val h.2.2) (fit_val hf.2.2)
  | .up v x y _, .join _ _ a c, i, true :: bs, hf, he, h => PathAt.snoc (path_at y c (2 * i + 1) bs hf.2.2 he h.2.2) (vt_val h.2.1) (fit_val hf.2.1)

theorem open_at {s : MachineState} {heap : Word} {tr : Tr} {p : VT × VT} {bs : List Bool} (h : PairAt s heap tr p) (he : Ends tr bs = true) (hb : bs ≠ []) :
    PathAt s heap (walk 1 bs) bs.length (openPair p bs) := by
  obtain ⟨hf, h1, h2⟩ := h
  cases tr with
  | tip r => exact hf.elim
  | join _ _ a c =>
    match bs, hb, he with
    | false :: bs, _, he => exact PathAt.snoc (i := 1) (b := false) (path_at p.1 a 2 bs hf.1 he h1) (vt_val h2) (fit_val hf.2)
    | true :: bs, _, he => exact PathAt.snoc (i := 1) (b := true) (path_at p.2 c 3 bs hf.2 he h2) (vt_val h1) (fit_val hf.1)

theorem route_ok : ∀ l < 4, ∀ lf < htN l, Ends (htShape l) (leafRoute l lf) = true ∧ walk 1 (leafRoute l lf) = lfN l lf ∧ (leafRoute l lf).length = pathLen l lf := by
  have blocks : ∀ l < 4, ∀ i < 8, ∀ j < min 128 (htN l - 128 * i),
      let lf := 128 * i + j
      Ends (htShape l) (leafRoute l lf) = true ∧ walk 1 (leafRoute l lf) = lfN l lf ∧
        (leafRoute l lf).length = pathLen l lf := by
    intro l hl i hi
    interval_cases l <;> interval_cases i <;> decide +kernel
  intro l hl lf hf
  have hn : ∀ k < 4, htN k ≤ 1024 := by decide
  have := hn l hl
  have h := blocks l hl (lf / 128) (by omega) (lf % 128) (by omega)
  rwa [Nat.div_add_mod] at h

theorem leaf_bound (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < htN l := by
  interval_cases l
  · exact p.lf0.isLt
  · exact p.lf1.isLt
  · exact p.lf2.isLt
  · exact p.lf3.isLt

theorem sibling_mem {l : Nat} {s : MachineState} {heap : Word} {q : VT × VT}
    (p : HTPos) (hl : l < 4) (h : PairAt s heap (htShape l) q) :
    NodeAt s (heap + BitVec.ofNat 64 (32 * (lfN l (p.leafAt l) ^^^ 1))) (sibling p l q) ∧
    InMerkle (sibling p l q) := by
  have hlf := leaf_bound p hl
  obtain ⟨he,hw,len⟩ := route_ok l hl _ hlf
  have pos : 0 < (leafRoute l (p.leafAt l)).length := by
    rw [len,pathLen]; have : 9 ≤ htHeight l := by interval_cases l <;> decide
    unfold shallow; split <;> omega
  have H := open_at h he (by rintro e; simp [e] at pos)
  rw [hw] at H
  refine ⟨by simpa only [sibling,authPath,pow_zero,Nat.div_one] using H.sib 0 pos, H.mer _ ?_⟩
  unfold sibling authPath
  rw [List.getD_eq_getElem _ _ (by rw [H.len]; exact pos)]
  exact List.getElem_mem _
end ShrincsGolfCandidate.S2769.Machine.HtS

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Carry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (nodeLo0 nodeLo1 Node)
open Ntt.Pass (w)
open HtS (lfN)
open Fold91 (split_code)
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def slot (l : Fin 4) := w (0x1a048+8*l.val)
def base (l : Fin 4) (i : Nat) := if l.val = 3 then 0x20000 else Retry.heap l i
def addr (l : Fin 4) (i lf : Nat) := w (base l i) + w (32 * (lfN l lf ^^^ 1))

def cHeadA : List (BitVec 32) :=
  [0x0001a337#32, 0x04033283#32, 0x00329393#32, 0x00730333#32, 0x05433423#32,
   0x00001e37#32, 0x007e0e33#32, 0x0e8e3303#32, 0x00300e93#32, 0x07d28463#32]
def cHeadB : List (BitVec 32) := [0x00100e93#32, 0x03d28863#32]
def c02A : List (BitVec 32) := [0x00020537#32, 0x00028663#32]
def c02B : List (BitVec 32) := [0x00008537#32, 0x20050513#32]
def c02C : List (BitVec 32) :=
  [0x40aa0533#32, 0x20030313#32, 0x0000be37#32, 0x7e0e0e13#32, 0x000053b7#32, 0x94038393#32, 0x0580006f#32]
def cL1A : List (BitVec 32) := [0x00018537#32, 0x10050513#32, 0x40aa0533#32, 0x3c000393#32, 0x00737463#32]
def cL1D : List (BitVec 32) := [0x3e030313#32]
def cL1B : List (BitVec 32) :=
  [0x02030313#32, 0x0000ee37#32, 0xdb7e0e13#32, 0x0000a3b7#32, 0x0fe38393#32, 0x0280006f#32]
def cL3A : List (BitVec 32) := [0x00020537#32, 0x13800393#32, 0x00737463#32]
def cL3D : List (BitVec 32) := [0x19c30313#32]
def cL3B : List (BitVec 32) :=
  [0x06430313#32, 0x0000de37#32, 0x763e0e13#32, 0x0000a3b7#32, 0x30138393#32]
def cTailIdx : List (BitVec 32) :=
  [0x00134313#32, 0x00531313#32, 0x00650533#32, 0x00053683#32, 0x00853703#32]
def cTailRes : List (BitVec 32) :=
  [0x03c6f6b3#32, 0x03c77733#32, 0x02770733#32, 0x00d70733#32, 0x03c77733#32]
def cTailEnd : List (BitVec 32) := [0x0001a2b7#32, 0x02e2bc23#32]

def sub : List (BitVec 32) :=
  cHeadA ++ (cHeadB ++ (c02A ++ (c02B ++ (c02C ++ (cL1A ++ (cL1D ++ (cL1B ++
    (cL3A ++ (cL3D ++ (cL3B ++ (cTailIdx ++ (cTailRes ++ (cTailEnd ++ [0x00008067#32])))))))))))))

theorem sub_length : sub.length = 57 := rfl

shrincs_block cHeadABlk := symRun { noAlias := true } cHeadA 0x4c4c#64 10
shrincs_block cHeadBBlk := symRun {} cHeadB 0x4c74#64 2
shrincs_block c02ABlk := symRun {} c02A 0x4c7c#64 2
shrincs_block c02BBlk := symRun {} c02B 0x4c84#64 2
shrincs_block c02CBlk := symRun {} c02C 0x4c8c#64 7
shrincs_block cL1ABlk := symRun {} cL1A 0x4ca8#64 5
shrincs_block cL1DBlk := symRun {} cL1D 0x4cbc#64 1
shrincs_block cL1BBlk := symRun {} cL1B 0x4cc0#64 6
shrincs_block cL3ABlk := symRun {} cL3A 0x4cd8#64 3
shrincs_block cL3DBlk := symRun {} cL3D 0x4ce4#64 1
shrincs_block cL3BBlk := symRun {} cL3B 0x4ce8#64 5
shrincs_block cTailIdxBlk := symRun {} cTailIdx 0x4cfc#64 5
shrincs_block cTailResBlk := symRun {} cTailRes 0x4d10#64 5
shrincs_block cTailEndBlk := symRun {} cTailEnd 0x4d24#64 2

variable {l : Fin 4} {im : Image} {s t : MachineState} {gd : PairedVerify.Item}
    {i : Nat} {q : VT × VT}

theorem room (l : Fin 4) {i lf : Nat} (hi : i < 26) (hl : lf < htN l) :
    let a := base l i + 32 * (lfN l lf ^^^ 1)
    0x20000 ≤ a ∧ a+16 ≤ MEMORY_BYTES ∧ a % 8 = 0 := by
  have lt : lfN l lf < 2048 := by
    unfold lfN shallow leafIdx
    split <;> fin_cases l <;> simp [htHeight,htN,htDeep] at * <;> omega
  have x := Nat.xor_lt_two_pow (n := 11) lt (by decide : 1 < 2^11)
  dsimp only
  unfold base Retry.heap Retry.base SFit.retry MEMORY_BYTES
  split_ifs <;> omega

theorem lfN_eq_02 (l : Fin 4) (h02 : l = 0 ∨ l = 2) {lf : Nat} (hl : lf < htN l) :
    w lf + 0x200#64 = w (lfN l lf) := by
  rcases h02 with rfl | rfl
  · change lf < 512 at hl
    rw [show (0x200#64 : Word) = w 512 from rfl,w,w,w,bv_ofNat_add]
    congr 1; change lf + 512 = lfN 0 lf
    simp only [lfN,shallow,leafIdx,htHeight,htDeep,show ¬ 512 ≤ lf by omega,if_false]; omega
  · change lf < 512 at hl
    rw [show (0x200#64 : Word) = w 512 from rfl,w,w,w,bv_ofNat_add]
    congr 1; change lf + 512 = lfN 2 lf
    simp only [lfN,shallow,leafIdx,htHeight,htDeep,show ¬ 512 ≤ lf by omega,if_false]; omega

theorem lfN_eq_1 {lf : Nat} (hl : lf < htN 1) :
    (if lf < 960 then w lf + 0x3e0#64 else w lf) + 0x20#64 = w (lfN 1 lf) := by
  change lf < 992 at hl
  by_cases h : lf < 960
  · rw [if_pos h,show (0x3e0#64 : Word) = w 992 from rfl,show (0x20#64 : Word) = w 32 from rfl,w,w,w,w,
      bv_ofNat_add,bv_ofNat_add]; congr 1
    simp only [lfN,shallow,leafIdx,htHeight,htDeep,show ¬ 960 ≤ lf by omega,if_false]; omega
  · rw [if_neg h,show (0x20#64 : Word) = w 32 from rfl,w,w,w,bv_ofNat_add]; congr 1
    simp only [lfN,shallow,leafIdx,htHeight,htDeep,show 960 ≤ lf by omega,if_true]; omega

theorem lfN_eq_3 {lf : Nat} (hl : lf < htN 3) :
    (if lf < 312 then w lf + 0x19c#64 else w lf) + 0x64#64 = w (lfN 3 lf) := by
  change lf < 412 at hl
  by_cases h : lf < 312
  · rw [if_pos h,show (0x19c#64 : Word) = w 412 from rfl,show (0x64#64 : Word) = w 100 from rfl,w,w,w,w,
      bv_ofNat_add,bv_ofNat_add]; congr 1
    simp only [lfN,shallow,leafIdx,htHeight,htDeep,show ¬ 312 ≤ lf by omega,if_false]; omega
  · rw [if_neg h,show (0x64#64 : Word) = w 100 from rfl,w,w,w,bv_ofNat_add]; congr 1
    simp only [lfN,shallow,leafIdx,htHeight,htDeep,show 312 ≤ lf by omega,if_true]; omega

theorem addr_calc (l : Fin 4) {lf : Nat} (hl : lf < htN l) :
    w (base l i) + ((w (lfN l lf) ^^^ 1#64) <<< 5) = addr l i lf := by
  have lt : lfN l lf < 2048 := by
    unfold lfN shallow leafIdx
    split <;> fin_cases l <;> simp [htHeight,htN,htDeep] at * <;> omega
  unfold addr
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [w,BitVec.toNat_shiftLeft,BitVec.toNat_xor,bv_ofNat_toNat_of_lt (by omega : lfN l lf < 2^64),
    show (1#64).toNat = 1 from rfl,Nat.shiftLeft_eq,BitVec.toNat_ofNat]
  omega

theorem sub_run (hc : CodeAt im 0x4c4c sub) (hp : s.pc = 0x4c4c)
    (tag : s.getMem 0x1a040 = w l.val) (hi : i < 26)
    (key : l.val ≠ 3 → s.getReg .x20 = w (Retry.recordAt l i))
    (pair : PairAt s (w (base l i)) (htShape l) q) (dg : Mid.DigMem s gd) :
    ∃ t k c, k ≤ 37 ∧ c ≤ 49 ∧ Steps im s k c t ∧ t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x5 = 0x1a000#64 ∧
      t.getMem 0x1a038 = w (auth0Strip l (sibling gd.pos l q)).2 ∧
      t.getMem (slot l) = s.getReg .x20 ∧
      ∀ a, a ≠ 0x1a038 → a ≠ slot l → t.getMem a = s.getMem a := by
  have hHA : CodeAt im 0x4c4c cHeadA := CodeAt.sub hc 0 10 (by decide)
  have hHB : CodeAt im 0x4c74 cHeadB := CodeAt.sub hc 10 2 (by decide)
  have h02A : CodeAt im 0x4c7c c02A := CodeAt.sub hc 12 2 (by decide)
  have h02B : CodeAt im 0x4c84 c02B := CodeAt.sub hc 14 2 (by decide)
  have h02C : CodeAt im 0x4c8c c02C := CodeAt.sub hc 16 7 (by decide)
  have hL1A : CodeAt im 0x4ca8 cL1A := CodeAt.sub hc 23 5 (by decide)
  have hL1D : CodeAt im 0x4cbc cL1D := CodeAt.sub hc 28 1 (by decide)
  have hL1B : CodeAt im 0x4cc0 cL1B := CodeAt.sub hc 29 6 (by decide)
  have hL3A : CodeAt im 0x4cd8 cL3A := CodeAt.sub hc 35 3 (by decide)
  have hL3D : CodeAt im 0x4ce4 cL3D := CodeAt.sub hc 38 1 (by decide)
  have hL3B : CodeAt im 0x4ce8 cL3B := CodeAt.sub hc 39 5 (by decide)
  have hTI : CodeAt im 0x4cfc cTailIdx := CodeAt.sub hc 44 5 (by decide)
  have hTR : CodeAt im 0x4d10 cTailRes := CodeAt.sub hc 49 5 (by decide)
  have hTE : CodeAt im 0x4d24 cTailEnd := CodeAt.sub hc 54 2 (by decide)
  have hRet : CodeAt im 0x4d2c [0x00008067#32] := CodeAt.sub hc 56 1 (by decide)
  have tag' : s.getMem 0x1a040#64 = w l.val := tag
  have lf := HtS.leaf_bound gd.pos l.isLt
  have dleaf := dg.leaf l l.isLt
  have hobA : cHeadABlk.res.obligs s := by
    simp only [Result.obligs,cHeadABlk.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,tag']
    fin_cases l <;> decide
  have sA := symRun_sound cHeadABlk hHA s hp hobA
  set vA := cHeadABlk.res.toState s with hvA
  have rA : RegsPreserved [.x5,.x6,.x7,.x28,.x29] s vA := SymState.regsPreserved rfl s _
  have vA_5 : vA.getReg .x5 = w l.val := by
    simp only [hvA,Result.toState_getReg,cHeadABlk.res,RegFile.get,E.eval,tag']
  have vA_slot : vA.getMem (slot l) = s.getReg .x20 := by
    simp only [hvA,Result.toState_getMem,cHeadABlk.res,memEval,Addr.eval,E.eval,BinOp.eval,tag']
    fin_cases l <;> rfl
  have vA_mem : ∀ a, a ≠ slot l → vA.getMem a = s.getMem a := by
    intro a ha
    simp only [hvA,Result.toState_getMem,cHeadABlk.res,memEval,Addr.eval,E.eval,BinOp.eval,tag']
    fin_cases l <;> rw [if_neg (by exact ha)]
  have vA_6 : vA.getReg .x6 = w (gd.pos.leafAt l) := by
    simp only [hvA,Result.toState_getReg,cHeadABlk.res,RegFile.get,E.eval,BinOp.eval,tag']
    fin_cases l <;> exact dleaf
  have vA_1 : vA.getReg .x1 = s.getReg .x1 := rA .x1 (by decide)
  have vA_20 : vA.getReg .x20 = s.getReg .x20 := rA .x20 (by decide)
  have sub_base (ne : l.val ≠ 3) : s.getReg .x20 - w (Retry.recordAt l 0 - Retry.heap l 0) =
      w (base l i) := by
    rw [key ne,base,if_neg ne,w,w,w]
    unfold Retry.recordAt Retry.heap Retry.base SFit.retry
    rw [bv_ofNat_sub (by split_ifs <;> omega) (by omega)]
    congr 1; split_ifs <;> omega
  -- Reach 0x4cfc with x10 = w (base l i), x6 = w (lfN l lf), x28 = w (htCarryT l), x7 = w (2^64 % htCarryT l)
  have toTail : ∃ u ku, ku ≤ 24 ∧ Steps im s ku ku u ∧ u.pc = 0x4cfc ∧
      u.getReg .x1 = s.getReg .x1 ∧ u.getReg .x10 = w (base l i) ∧
      u.getReg .x6 = w (lfN l (gd.pos.leafAt l)) ∧
      (u.getReg .x28).toNat = htCarryT l ∧ (u.getReg .x7).toNat = 2^64 % htCarryT l ∧
      u.getMem (slot l) = s.getReg .x20 ∧ ∀ a, a ≠ slot l → u.getMem a = s.getMem a := by
    fin_cases l
    · -- l = 0
      have pA : vA.pc = 0x4c74 := by simp only [hvA,Result.toState_pc,cHeadABlk.res,E.eval,CmpOp.eval,tag']; decide
      have sB := symRun_sound cHeadBBlk hHB vA pA trivial
      set vB := cHeadBBlk.res.toState vA with hvB
      have rB : RegsPreserved [.x29] vA vB := SymState.regsPreserved rfl vA _
      have mB : ∀ a, vB.getMem a = vA.getMem a := SymState.memEq_of_nil rfl vA _
      have pB : vB.pc = 0x4c7c := by simp only [hvB,Result.toState_pc,cHeadBBlk.res,E.eval,CmpOp.eval,vA_5]; decide
      have s02A := symRun_sound c02ABlk h02A vB pB trivial
      set vC := c02ABlk.res.toState vB with hvC
      have rC : RegsPreserved [.x10] vB vC := SymState.regsPreserved rfl vB _
      have mC : ∀ a, vC.getMem a = vB.getMem a := SymState.memEq_of_nil rfl vB _
      have pC : vC.pc = 0x4c8c := by
        simp only [hvC,Result.toState_pc,c02ABlk.res,E.eval,CmpOp.eval,rB .x5 (by decide),vA_5]; decide
      have s02C := symRun_sound c02CBlk h02C vC pC trivial
      set u := c02CBlk.res.toState vC with hu
      have rU : RegsPreserved [.x6,.x7,.x10,.x28] vC u := SymState.regsPreserved rfl vC _
      have mU : ∀ a, u.getMem a = vC.getMem a := SymState.memEq_of_nil rfl vC _
      have u10 : u.getReg .x10 = w (base 0 i) := by
        have h20 : vC.getReg .x20 = s.getReg .x20 := (rC .x20 (by decide)).trans ((rB .x20 (by decide)).trans vA_20)
        have hsub0 : (0x20000#64 : Word) = w (Retry.recordAt 0 0 - Retry.heap 0 0) := by decide
        rw [hu,Result.toState_getReg]
        simp only [c02CBlk.res,RegFile.get,E.eval,BinOp.eval,h20]
        change s.getReg .x20 - 0x20000#64 = _; rw [hsub0]; exact sub_base (by decide)
      have u6 : u.getReg .x6 = w (lfN 0 (gd.pos.leafAt 0)) := by
        have h6 : vC.getReg .x6 = w (gd.pos.leafAt 0) := (rC .x6 (by decide)).trans ((rB .x6 (by decide)).trans vA_6)
        simp only [hu,Result.toState_getReg,c02CBlk.res,RegFile.get,E.eval,BinOp.eval,h6]
        exact lfN_eq_02 0 (.inl rfl) lf
      exact ⟨u,21,by decide,((sA.trans sB).trans s02A).trans s02C,rfl,
        (rU .x1 (by decide)).trans ((rC .x1 (by decide)).trans ((rB .x1 (by decide)).trans vA_1)),
        u10,u6,
        by simp only [hu,Result.toState_getReg,c02CBlk.res,RegFile.get,E.eval]; decide,
        by simp only [hu,Result.toState_getReg,c02CBlk.res,RegFile.get,E.eval]; decide,
        (mU _).trans ((mC _).trans ((mB _).trans vA_slot)),
        fun a ha => (mU a).trans ((mC a).trans ((mB a).trans (vA_mem a ha)))⟩
    · -- l = 1
      have pA : vA.pc = 0x4c74 := by simp only [hvA,Result.toState_pc,cHeadABlk.res,E.eval,CmpOp.eval,tag']; decide
      have sB := symRun_sound cHeadBBlk hHB vA pA trivial
      set vB := cHeadBBlk.res.toState vA with hvB
      have rB : RegsPreserved [.x29] vA vB := SymState.regsPreserved rfl vA _
      have mB : ∀ a, vB.getMem a = vA.getMem a := SymState.memEq_of_nil rfl vA _
      have pB : vB.pc = 0x4ca8 := by simp only [hvB,Result.toState_pc,cHeadBBlk.res,E.eval,CmpOp.eval,vA_5]; decide
      have s1A := symRun_sound cL1ABlk hL1A vB pB trivial
      set vC := cL1ABlk.res.toState vB with hvC
      have rC : RegsPreserved [.x7,.x10] vB vC := SymState.regsPreserved rfl vB _
      have mC : ∀ a, vC.getMem a = vB.getMem a := SymState.memEq_of_nil rfl vB _
      have vC_6 : vC.getReg .x6 = w (gd.pos.leafAt 1) := (rC .x6 (by decide)).trans ((rB .x6 (by decide)).trans vA_6)
      have vC_10 : vC.getReg .x10 = w (base 1 i) := by
        have h20 : vB.getReg .x20 = s.getReg .x20 := (rB .x20 (by decide)).trans vA_20
        have hsub1 : (0x18100#64 : Word) = w (Retry.recordAt 1 0 - Retry.heap 1 0) := by decide
        have hstep : ∀ st : MachineState, (cL1ABlk.res.toState st).getReg .x10 = st.getReg .x20 - 0x18100#64 := by
          intro st; simp only [Result.toState_getReg,cL1ABlk.res,RegFile.get,E.eval,BinOp.eval]
          rw [BitVec.sub_eq_add_neg]; congr 1
        rw [hvC,hstep,h20,hsub1]; exact sub_base (by decide)
      have vC_1 : vC.getReg .x1 = s.getReg .x1 := (rC .x1 (by decide)).trans ((rB .x1 (by decide)).trans vA_1)
      have ult_iff : (w (gd.pos.leafAt 1)).ult 0x3c0#64 = decide (gd.pos.leafAt 1 < 960) := by
        have : gd.pos.leafAt 1 < 992 := lf
        simp only [BitVec.ult,w,bv_ofNat_toNat_of_lt (by omega : gd.pos.leafAt 1 < 2^64),
          show (0x3c0#64 : Word).toNat = 960 from rfl]
      have mid1 : ∃ vD kD, kD ≤ 18 ∧ Steps im s kD kD vD ∧ vD.pc = 0x4cc0 ∧
          vD.getReg .x1 = s.getReg .x1 ∧ vD.getReg .x10 = w (base 1 i) ∧
          vD.getReg .x6 = (if gd.pos.leafAt 1 < 960 then w (gd.pos.leafAt 1) + 0x3e0#64 else w (gd.pos.leafAt 1)) ∧
          ∀ a, vD.getMem a = vA.getMem a := by
        by_cases hlt : gd.pos.leafAt 1 < 960
        · have pC : vC.pc = 0x4cbc := by
            simp only [hvC,Result.toState_pc,cL1ABlk.res,E.eval,CmpOp.eval,rB .x6 (by decide),vA_6,ult_iff,hlt]; decide
          have s1D := symRun_sound cL1DBlk hL1D vC pC trivial
          set vD := cL1DBlk.res.toState vC with hvD
          have rD : RegsPreserved [.x6] vC vD := SymState.regsPreserved rfl vC _
          have mD : ∀ a, vD.getMem a = vC.getMem a := SymState.memEq_of_nil rfl vC _
          refine ⟨vD,18,by decide,((sA.trans sB).trans s1A).trans s1D,rfl,
            (rD .x1 (by decide)).trans vC_1,(rD .x10 (by decide)).trans vC_10,?_,
            fun a => (mD a).trans ((mC a).trans (mB a))⟩
          rw [if_pos hlt]
          simp only [hvD,Result.toState_getReg,cL1DBlk.res,RegFile.get,E.eval,BinOp.eval,vC_6]
        · have pC : vC.pc = 0x4cc0 := by
            simp only [hvC,Result.toState_pc,cL1ABlk.res,E.eval,CmpOp.eval,rB .x6 (by decide),vA_6,ult_iff,hlt]; decide
          refine ⟨vC,17,by decide,(sA.trans sB).trans s1A,pC,vC_1,vC_10,?_,fun a => (mC a).trans (mB a)⟩
          rw [if_neg hlt]; exact vC_6
      obtain ⟨vD,kD,hkD,sD,pD,vD_1,vD_10,vD_6,mD⟩ := mid1
      have s1B := symRun_sound cL1BBlk hL1B vD pD trivial
      set u := cL1BBlk.res.toState vD with hu
      have rU : RegsPreserved [.x6,.x7,.x28] vD u := SymState.regsPreserved rfl vD _
      have mU : ∀ a, u.getMem a = vD.getMem a := SymState.memEq_of_nil rfl vD _
      have u6 : u.getReg .x6 = w (lfN 1 (gd.pos.leafAt 1)) := by
        simp only [hu,Result.toState_getReg,cL1BBlk.res,RegFile.get,E.eval,BinOp.eval,vD_6]
        exact lfN_eq_1 lf
      exact ⟨u,kD+6,by omega,sD.trans s1B,rfl,(rU .x1 (by decide)).trans vD_1,
        (rU .x10 (by decide)).trans vD_10,u6,
        by simp only [hu,Result.toState_getReg,cL1BBlk.res,RegFile.get,E.eval]; decide,
        by simp only [hu,Result.toState_getReg,cL1BBlk.res,RegFile.get,E.eval]; decide,
        (mU _).trans ((mD _).trans vA_slot),fun a ha => (mU a).trans ((mD a).trans (vA_mem a ha))⟩
    · -- l = 2
      have pA : vA.pc = 0x4c74 := by simp only [hvA,Result.toState_pc,cHeadABlk.res,E.eval,CmpOp.eval,tag']; decide
      have sB := symRun_sound cHeadBBlk hHB vA pA trivial
      set vB := cHeadBBlk.res.toState vA with hvB
      have rB : RegsPreserved [.x29] vA vB := SymState.regsPreserved rfl vA _
      have mB : ∀ a, vB.getMem a = vA.getMem a := SymState.memEq_of_nil rfl vA _
      have pB : vB.pc = 0x4c7c := by simp only [hvB,Result.toState_pc,cHeadBBlk.res,E.eval,CmpOp.eval,vA_5]; decide
      have s02A := symRun_sound c02ABlk h02A vB pB trivial
      set vC := c02ABlk.res.toState vB with hvC
      have rC : RegsPreserved [.x10] vB vC := SymState.regsPreserved rfl vB _
      have mC : ∀ a, vC.getMem a = vB.getMem a := SymState.memEq_of_nil rfl vB _
      have pC : vC.pc = 0x4c84 := by
        simp only [hvC,Result.toState_pc,c02ABlk.res,E.eval,CmpOp.eval,rB .x5 (by decide),vA_5]; decide
      have s02B := symRun_sound c02BBlk h02B vC pC trivial
      set vD := c02BBlk.res.toState vC with hvD
      have rD : RegsPreserved [.x10] vC vD := SymState.regsPreserved rfl vC _
      have mD : ∀ a, vD.getMem a = vC.getMem a := SymState.memEq_of_nil rfl vC _
      have s02C := symRun_sound c02CBlk h02C vD rfl trivial
      set u := c02CBlk.res.toState vD with hu
      have rU : RegsPreserved [.x6,.x7,.x10,.x28] vD u := SymState.regsPreserved rfl vD _
      have mU : ∀ a, u.getMem a = vD.getMem a := SymState.memEq_of_nil rfl vD _
      have u10 : u.getReg .x10 = w (base 2 i) := by
        have h20 : vD.getReg .x20 = s.getReg .x20 :=
          (rD .x20 (by decide)).trans ((rC .x20 (by decide)).trans ((rB .x20 (by decide)).trans vA_20))
        have h10 : vD.getReg .x10 = 0x8200#64 := rfl
        have hsub2 : (0x8200#64 : Word) = w (Retry.recordAt 2 0 - Retry.heap 2 0) := by decide
        rw [hu,Result.toState_getReg]
        simp only [c02CBlk.res,RegFile.get,E.eval,BinOp.eval,h20,h10]
        rw [hsub2]; exact sub_base (by decide)
      have u6 : u.getReg .x6 = w (lfN 2 (gd.pos.leafAt 2)) := by
        have h6 : vD.getReg .x6 = w (gd.pos.leafAt 2) :=
          (rD .x6 (by decide)).trans ((rC .x6 (by decide)).trans ((rB .x6 (by decide)).trans vA_6))
        simp only [hu,Result.toState_getReg,c02CBlk.res,RegFile.get,E.eval,BinOp.eval,h6]
        exact lfN_eq_02 2 (.inr rfl) lf
      exact ⟨u,23,by decide,(((sA.trans sB).trans s02A).trans s02B).trans s02C,rfl,
        (rU .x1 (by decide)).trans ((rD .x1 (by decide)).trans ((rC .x1 (by decide)).trans ((rB .x1 (by decide)).trans vA_1))),
        u10,u6,
        by simp only [hu,Result.toState_getReg,c02CBlk.res,RegFile.get,E.eval]; decide,
        by simp only [hu,Result.toState_getReg,c02CBlk.res,RegFile.get,E.eval]; decide,
        (mU _).trans ((mD _).trans ((mC _).trans ((mB _).trans vA_slot))),
        fun a ha => (mU a).trans ((mD a).trans ((mC a).trans ((mB a).trans (vA_mem a ha))))⟩
    · -- l = 3
      have pA : vA.pc = 0x4cd8 := by simp only [hvA,Result.toState_pc,cHeadABlk.res,E.eval,CmpOp.eval,tag']; decide
      have s3A := symRun_sound cL3ABlk hL3A vA pA trivial
      set vC := cL3ABlk.res.toState vA with hvC
      have rC : RegsPreserved [.x7,.x10] vA vC := SymState.regsPreserved rfl vA _
      have mC : ∀ a, vC.getMem a = vA.getMem a := SymState.memEq_of_nil rfl vA _
      have vC_6 : vC.getReg .x6 = w (gd.pos.leafAt 3) := (rC .x6 (by decide)).trans vA_6
      have vC_10 : vC.getReg .x10 = w (base 3 i) := rfl
      have vC_1 : vC.getReg .x1 = s.getReg .x1 := (rC .x1 (by decide)).trans vA_1
      have ult_iff : (w (gd.pos.leafAt 3)).ult 0x138#64 = decide (gd.pos.leafAt 3 < 312) := by
        have : gd.pos.leafAt 3 < 412 := lf
        simp only [BitVec.ult,w,bv_ofNat_toNat_of_lt (by omega : gd.pos.leafAt 3 < 2^64),
          show (0x138#64 : Word).toNat = 312 from rfl]
      have mid3 : ∃ vD kD, kD ≤ 14 ∧ Steps im s kD kD vD ∧ vD.pc = 0x4ce8 ∧
          vD.getReg .x1 = s.getReg .x1 ∧ vD.getReg .x10 = w (base 3 i) ∧
          vD.getReg .x6 = (if gd.pos.leafAt 3 < 312 then w (gd.pos.leafAt 3) + 0x19c#64 else w (gd.pos.leafAt 3)) ∧
          ∀ a, vD.getMem a = vA.getMem a := by
        by_cases hlt : gd.pos.leafAt 3 < 312
        · have pC : vC.pc = 0x4ce4 := by
            simp only [hvC,Result.toState_pc,cL3ABlk.res,E.eval,CmpOp.eval,vA_6,ult_iff,hlt]; decide
          have s3D := symRun_sound cL3DBlk hL3D vC pC trivial
          set vD := cL3DBlk.res.toState vC with hvD
          have rD : RegsPreserved [.x6] vC vD := SymState.regsPreserved rfl vC _
          have mD : ∀ a, vD.getMem a = vC.getMem a := SymState.memEq_of_nil rfl vC _
          refine ⟨vD,14,by decide,(sA.trans s3A).trans s3D,rfl,
            (rD .x1 (by decide)).trans vC_1,(rD .x10 (by decide)).trans vC_10,?_,
            fun a => (mD a).trans (mC a)⟩
          rw [if_pos hlt]
          simp only [hvD,Result.toState_getReg,cL3DBlk.res,RegFile.get,E.eval,BinOp.eval,vC_6]
        · have pC : vC.pc = 0x4ce8 := by
            simp only [hvC,Result.toState_pc,cL3ABlk.res,E.eval,CmpOp.eval,vA_6,ult_iff,hlt]; decide
          refine ⟨vC,13,by decide,sA.trans s3A,pC,vC_1,vC_10,?_,mC⟩
          rw [if_neg hlt]; exact vC_6
      obtain ⟨vD,kD,hkD,sD,pD,vD_1,vD_10,vD_6,mD⟩ := mid3
      have s3B := symRun_sound cL3BBlk hL3B vD pD trivial
      set u := cL3BBlk.res.toState vD with hu
      have rU : RegsPreserved [.x6,.x7,.x28] vD u := SymState.regsPreserved rfl vD _
      have mU : ∀ a, u.getMem a = vD.getMem a := SymState.memEq_of_nil rfl vD _
      have u6 : u.getReg .x6 = w (lfN 3 (gd.pos.leafAt 3)) := by
        simp only [hu,Result.toState_getReg,cL3BBlk.res,RegFile.get,E.eval,BinOp.eval,vD_6]
        exact lfN_eq_3 lf
      exact ⟨u,kD+5,by omega,sD.trans s3B,rfl,(rU .x1 (by decide)).trans vD_1,
        (rU .x10 (by decide)).trans vD_10,u6,
        by simp only [hu,Result.toState_getReg,cL3BBlk.res,RegFile.get,E.eval]; decide,
        by simp only [hu,Result.toState_getReg,cL3BBlk.res,RegFile.get,E.eval]; decide,
        (mU _).trans ((mD _).trans vA_slot),fun a ha => (mU a).trans ((mD a).trans (vA_mem a ha))⟩
  obtain ⟨u,ku,hku,su,pu,u1,u10,u6,u28,u7,uslot,umem⟩ := toTail
  -- cTailIdx
  have haddr : u.getReg .x10 + ((u.getReg .x6 ^^^ 1#64) <<< 5) = addr l i (gd.pos.leafAt l) := by
    rw [u10,u6]; exact addr_calc l lf
  have sep := room l hi lf
  have hobI : cTailIdxBlk.res.obligs u := by
    simp only [Result.obligs,cTailIdxBlk.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero]
    change accessValid (u.getReg .x10 + ((u.getReg .x6 ^^^ 1#64) <<< 5) + 8#64) 8 = true ∧
      accessValid (u.getReg .x10 + ((u.getReg .x6 ^^^ 1#64) <<< 5)) 8 = true
    rw [haddr,addr,w,w,bv_ofNat_add,show (8#64 : Word) = w 8 from rfl,w,bv_ofNat_add]
    constructor <;> apply accessValid_of_align8 <;> omega
  have sI := symRun_sound cTailIdxBlk hTI u pu hobI
  set vI := cTailIdxBlk.res.toState u with hvI
  have rI : RegsPreserved [.x6,.x10,.x13,.x14] u vI := SymState.regsPreserved rfl u _
  have mI : ∀ a, vI.getMem a = u.getMem a := SymState.memEq_of_nil rfl u _
  obtain ⟨sib,hv⟩ := HtS.sibling_mem gd.pos l.isLt pair
  have slotBound : 0x1a048 ≤ (slot l).toNat ∧ (slot l).toNat ≤ 0x1a060 := by fin_cases l <;> decide
  have away (k : Nat) (hk : k ≤ 8) : addr l i (gd.pos.leafAt l) + w k ≠ slot l := by
    unfold addr w Ne
    rw [bv_ofNat_add,bv_ofNat_add,← BitVec.toNat_inj,bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at sep; omega)]
    omega
  have vI_13 : vI.getReg .x13 = nodeLo0 (sibling gd.pos l q) := by
    simp only [hvI,Result.toState_getReg,cTailIdxBlk.res,RegFile.get,E.eval,BinOp.eval]
    change u.getMem (u.getReg .x10 + ((u.getReg .x6 ^^^ 1#64) <<< 5)) = _
    rw [haddr,umem _ (by simpa using away 0 (by decide))]; exact sib.1
  have vI_14 : vI.getReg .x14 = nodeLo1 (sibling gd.pos l q) := by
    simp only [hvI,Result.toState_getReg,cTailIdxBlk.res,RegFile.get,E.eval,BinOp.eval]
    change u.getMem (u.getReg .x10 + ((u.getReg .x6 ^^^ 1#64) <<< 5) + 8#64) = _
    rw [haddr,umem _ (away 8 le_rfl)]; exact sib.2.1
  -- cTailRes
  have sR := symRun_sound cTailResBlk hTR vI rfl trivial
  set vR := cTailResBlk.res.toState vI with hvR
  have rR : RegsPreserved [.x13,.x14] vI vR := SymState.regsPreserved rfl vI _
  have mR : ∀ a, vR.getMem a = vI.getMem a := SymState.memEq_of_nil rfl vI _
  have cap : 0 < htCarryT l ∧ htCarryT l ≤ 2^20 := by fin_cases l <;> decide
  have vR_14 : vR.getReg .x14 = w (auth0Strip l (sibling gd.pos l q)).2 := by
    have h28 : (vI.getReg .x28).toNat = htCarryT l := by rw [rI .x28 (by decide)]; exact u28
    have h7 : (vI.getReg .x7).toNat = 2^64 % htCarryT l := by rw [rI .x7 (by decide)]; exact u7
    have hval : (vR.getReg .x14).toNat = (sibling gd.pos l q).toNat % htCarryT l := by
      simp only [hvR,Result.toState_getReg,cTailResBlk.res,RegFile.get,E.eval,BinOp.eval,vI_13,vI_14]
      rw [← h28]
      exact Sr.residue_eq _ _ _ (by omega) (by omega) (by rw [h28]; exact h7) (.inl hv)
    rw [← BitVec.toNat_inj,hval,w]
    change (sibling gd.pos l q).toNat % htCarryT l = (BitVec.ofNat 64 ((sibling gd.pos l q).toNat % htCarryT l)).toNat
    exact (bv_ofNat_toNat_of_lt (lt_of_lt_of_le (Nat.mod_lt _ cap.1) (by omega))).symm
  -- cTailEnd
  have sE := symRun_sound cTailEndBlk hTE vR rfl (by simp only [Result.obligs,cTailEndBlk.res,Oblig.all])
  set vE := cTailEndBlk.res.toState vR with hvE
  have rE : RegsPreserved [.x5] vR vE := SymState.regsPreserved rfl vR _
  have vE_1 : vE.getReg .x1 = s.getReg .x1 :=
    (rE .x1 (by decide)).trans ((rR .x1 (by decide)).trans ((rI .x1 (by decide)).trans u1))
  have sRet := Steps.of_ret hRet 0 rfl vE rfl
  rw [vE_1] at sRet
  refine ⟨_,ku+5+5+2+1,ku+5+17+2+1,by omega,by omega,
    ((((su.trans sI).trans sR).trans sE).trans sRet),rfl,rfl,vR_14,?_,?_⟩
  · change vE.getMem (slot l) = s.getReg .x20
    have hne : slot l ≠ 0x1a038#64 := by fin_cases l <;> decide
    simp only [hvE,Result.toState_getMem,cTailEndBlk.res,memEval,Addr.eval,E.eval,hne,if_false]
    exact (mR _).trans ((mI _).trans uslot)
  · intro a ha hb
    change vE.getMem a = s.getMem a
    have ha' : a ≠ 0x1a038#64 := ha
    simp only [hvE,Result.toState_getMem,cTailEndBlk.res,memEval,Addr.eval,E.eval,ha',if_false]
    exact (mR a).trans ((mI a).trans (umem a hb))

end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Carry

namespace ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2795 (skSeedOf)
open Ntt.Pass (w)
open Starts (Parts)
open Fold91 (split_code)
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def parent (l : Fin 3) : Fin 4 := ⟨l.val+1,by omega⟩
def exit (l : Fin 3) : BitVec 32 := ![0x3240106f#32, 0x2e80106f#32, 0x2ac0106f#32] l

def startCode : List (BitVec 32) := [0x00300293#32, 0x0001a337#32, 0x04533023#32]
def loopChk : List (BitVec 32) := [0x0402b303#32, 0x240300e3#32]
def loopDec : List (BitVec 32) :=
  [0xfff30313#32, 0x0462b023#32, 0x00fd81b7#32, 0x94018193#32, 0x00fa0137#32]
def loopDisp : List (BitVec 32) :=
  [0x03c00313#32, 0x02628333#32, 0x000033b7#32, 0x00730333#32, 0x7ac30067#32]
def loopCode : List (BitVec 32) :=
  [0x1d8000ef#32] ++ (loopChk ++ (loopDec ++ ([0x018000ef#32] ++ loopDisp)))

def rowCode : List (BitVec 32) :=
  startCode ++ (loopCode ++ (Winner.loadLShift ++ (Winner.loadHdr ++ (Winner.stageCode ++
    (FreshRows.freshCode ++ (FreshRows.searchCode ++ (Store.writeCode ++ (Store.missCode ++
      (Carry.sub ++ Winner.helperSub)))))))))

def moved1Paths : List (BitVec 32) := [
  0x000012b7#32, 0x1182b303#32, 0x00531313#32, 0x000039b7#32, 0x0a098993#32, 0x006989b3#32, 0x0602b823#32, 0x0602bc23#32,
  0x0802b023#32, 0x0802b423#32, 0x0a028413#32, 0x00002a37#32, 0xa20a0a13#32, 0x00028b13#32, 0x0001abb7#32, 0x048bb483#32,
  0x000202b7#32, 0x405484b3#32, 0x0e8b3903#32, 0x20090913#32, 0x0000b6b7#32, 0x7e068693#32, 0x865fdaef#32, 0x0900006f#32]
def moved1Slot : List (BitVec 32) := [
  0x0204e303#32, 0x08031e63#32, 0x01c4e303#32, 0x00141413#32, 0x00640433#32, 0x00641493#32, 0x012484b3#32, 0x0184e303#32,
  0x0004e383#32, 0x20737e63#32, 0x0284b383#32, 0xfc039ae3#32, 0x2300106f#32, 0x0006b603#32, 0x0086b683#32, 0x00073783#32,
  0x00873803#32, 0x0104b383#32, 0x01039393#32, 0x60038393#32, 0xffc28293#32, 0x01c29293#32, 0x00538533#32, 0x0e0b3583#32,
  0x0e40006f#32, 0x000022b7#32, 0x80028293#32, 0x00002337#32, 0x93030313#32, 0x00058393#32, 0x0002be03#32, 0x02ae0e33#32,
  0x007e0e33#32, 0x020e1e93#32, 0x020ede93#32, 0x01d2b023#32, 0x020e5393#32, 0x00828293#32, 0xfe62e0e3#32, 0x000f8067#32,
  0x00741393#32, 0x012383b3#32, 0x01c4ee03#32, 0x000e0863#32, 0x0183ec03#32, 0x00030c93#32, 0x00c0006f#32, 0x00030c13#32,
  0x0583ec83#32, 0x0083ee83#32, 0x0483ef03#32, 0x001c1f93#32, 0x018f8fb3#32, 0x003f9f93#32, 0x01fe86b3#32, 0xfe868693#32,
  0x001c9f93#32, 0x019f8fb3#32, 0x003f9f93#32, 0x01ff0733#32, 0xfe870713#32, 0x00068e93#32, 0x000e0463#32, 0x00070e93#32,
  0x014eee83#32, 0x03d4a023#32, 0x00100313#32, 0x12640c63#32, 0x0284b283#32, 0x00300313#32, 0x1662ea63#32, 0xf0629ce3#32,
  0x1e8010ef#32, 0x03039393#32, 0x0e0b3583#32, 0x007585b3#32, 0x00189893#32, 0x01170733#32, 0x02871713#32, 0x50070513#32,
  0x000d0c93#32, 0x00ab3023#32, 0x00bb3423#32, 0x00cb3823#32, 0x00db3c23#32, 0x02fb3023#32, 0x030b3423#32, 0x020b3823#32,
  0x020b3c23#32, 0xc94fe06f#32, 0x0004b603#32, 0x0084b683#32, 0x0104b703#32, 0x0204b783#32, 0x0284b803#32, 0x0304b883#32,
  0x01099313#32, 0x006b8533#32, 0x00040593#32, 0xd54fd0ef#32, 0x08700693#32, 0xcd0fd0ef#32, 0x00a93023#32, 0x00b93423#32,
  0x00c93823#32, 0x0100006f#32, 0x00f91337#32, 0xe4616ae3#32, 0xb08fe06f#32, 0x04048493#32, 0x02090913#32, 0x00198993#32,
  0xfb4994e3#32, 0x000042b7#32, 0x5302b303#32, 0xfff30313#32, 0x5262b823#32, 0x6f90006f#32, 0x00000013#32, 0x00001537#32,
  0x0e853283#32, 0x00c29293#32, 0x00428293#32, 0x00553023#32, 0x0e053283#32, 0x0092d293#32, 0x00553423#32, 0x00060337#32,
  0x04033283#32, 0x00553823#32, 0x04833283#32, 0x00553c23#32, 0x06033283#32, 0x02553023#32, 0x06833283#32, 0x02553423#32,
  0x02053823#32, 0x02053c23#32, 0x00000293#32, 0x04000593#32, 0x04050613#32, 0x00000073#32, 0x000022b7#32, 0xc4828067#32,
  0x0440006f#32, 0x0040006f#32, 0xf15fc1ef#32, 0x419a82b3#32, 0x01800313#32, 0x0262d2b3#32, 0xfff28293#32, 0x080db303#32,
  0x088db383#32, 0x020d8e13#32, 0x01c38863#32, 0x00028393#32, 0x00030293#32, 0x00038313#32, 0x00128c93#32, 0x00130c13#32,
  0x1850006f#32, 0x00fa0137#32, 0x949ff06f#32, 0x00c0106f#32, 0x0143d393#32, 0x007585b3#32, 0x00008067#32, 0x00000013#32]
theorem moved1Slot_length : moved1Slot.length = 168 := by decide +kernel
def moved1 : List (BitVec 32) := moved1Slot ++ moved1Paths
def pad14 : List (BitVec 32) := [
  0x050bb483#32, 0x000182b7#32, 0x10028293#32, 0x405484b3#32, 0x0f0b3283#32, 0x3c02b313#32, 0x40600333#32, 0x3e037313#32,
  0x02028913#32, 0x00690933#32, 0x0000e6b7#32, 0xdb768693#32, 0xfa0fdaef#32, 0xea5fd06f#32]
def moved2Head : List (BitVec 32) := [
  0xca4fdaef#32, 0x000204b7#32, 0x100b3283#32, 0x1382b313#32, 0x40600333#32, 0x19c37313#32, 0x06428913#32, 0x00690933#32,
  0x0000d6b7#32, 0x76368693#32, 0xc7cfdaef#32, 0xb78fd06f#32, 0x00000013#32, 0x00000013#32]
def moved2Tail : List (BitVec 32) := [
  0x00194293#32, 0x00529293#32, 0x005482b3#32, 0x0002b503#32, 0x0082b583#32, 0x0102b603#32, 0x00a9b023#32, 0x00b9b423#32,
  0x00c9b823#32, 0x02098993#32, 0x00195913#32, 0xfc791ae3#32, 0x000a8067#32]
def moved2 : List (BitVec 32) := moved2Head ++ (Store.copyCode ++ moved2Tail)
theorem moved1Paths_length : moved1Paths.length = 24 := rfl
theorem moved1_length : moved1.length = 192 := by
  simp only [moved1, List.length_append, moved1Slot_length, moved1Paths_length]
theorem pad14_length : pad14.length = 14 := rfl
theorem moved2Head_length : moved2Head.length = 14 := rfl
theorem moved2Tail_length : moved2Tail.length = 13 := rfl
theorem moved2_length : moved2.length = 33 := by
  simp only [moved2, List.length_append, moved2Head_length, Store.copyCode_length, moved2Tail_length]
theorem startCode_length : startCode.length = 3 := rfl
theorem loopCode_length : loopCode.length = 14 := rfl
theorem rowCode_length : rowCode.length = 198 := rfl

def body : List (BitVec 32) :=
  rowCode ++ (moved1 ++ (Winner.helperTail ++ (pad14 ++ (DpBoot.embedded ++
    (Store.shared ++ moved2)))))

theorem body_length : body.length = 661 := by
  simp only [body,List.length_append,rowCode_length,moved1_length,Winner.helperTail_length,pad14_length,
    DpBoot.embedded_length,Store.shared_length,moved2_length]

shrincs_block startBlk := symRun {} startCode 0x4a68#64 3
shrincs_block loopChkBlk := symRun {} loopChk 0x4a78#64 2
shrincs_block loopDecBlk := symRun {} loopDec 0x4a80#64 5
shrincs_block loopDispBlk := symRun {} (loopDisp.take 4) 0x4a98#64 4

variable {l : Fin 3} {p : Parts} {s t : MachineState} {gd : PairedVerify.Item}
    {cache : PrefixCache} {sk : SecretKey} {msg : Message} {top : Scheme.Top}
    {x : BitVec 256} {fuel i j n : Nat} {q : VT × VT}

structure Layout (p : Parts) : Prop where
  extra : p.extra = Mid.Pack.pool
  yes : p.win = 0x5290206f
  no : p.fail = 0x0fd0206f
  back : p.exit = exit

theorem data_addr (fit : p.Fits) (_layout : Layout p) : dataBase p.runtime = 0xfd7940 :=
  p.base_addr fit

structure HoleSites (im : Image) : Prop where
  slot : CodeAt im 0x4d80 moved1Slot
  p0 : CodeAt im 0x5020 moved1Paths
  p1 : CodeAt im 0x510c pad14
  p2h : CodeAt im 0x5438 moved2Head
  p2t : CodeAt im 0x5488 moved2Tail

structure At (p : Parts) : Prop where
  start : CodeAt p.image 0x4a68 startCode
  loop : CodeAt p.image 0x4a74 loopCode
  carry : CodeAt p.image 0x4c4c Carry.sub
  linked : Store.Linked p
  holes : HoleSites p.image

theorem embedded_at {im : Image} (hc : CodeAt im 0x4a68 body) :
    CodeAt im 0x5144 DpBoot.embedded ∧ CodeAt im 0x4d80 moved1Slot := by
  obtain ⟨_,r⟩ := split_code hc
  rw [Fold91.next,rowCode_length] at r
  change CodeAt im 0x4d80 _ at r
  obtain ⟨mv1,r⟩ := split_code r
  rw [Fold91.next,moved1_length] at r
  change CodeAt im 0x5080 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,Winner.helperTail_length] at r
  change CodeAt im 0x510c _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,pad14_length] at r
  change CodeAt im 0x5144 _ at r
  exact ⟨(split_code r).1, (split_code mv1).1⟩

theorem linked (h : Layout p) (hc : CodeAt p.image 0x4a68 body) : At p := by
  obtain ⟨rc,r⟩ := split_code hc
  rw [Fold91.next,rowCode_length] at r
  change CodeAt p.image 0x4d80 _ at r
  obtain ⟨mv1,r⟩ := split_code r
  rw [Fold91.next,moved1_length] at r
  change CodeAt p.image 0x5080 _ at r
  obtain ⟨htail,r⟩ := split_code r
  rw [Fold91.next,Winner.helperTail_length] at r
  change CodeAt p.image 0x510c _ at r
  obtain ⟨hp14,r⟩ := split_code r
  rw [Fold91.next,pad14_length] at r
  change CodeAt p.image 0x5144 _ at r
  obtain ⟨_,r⟩ := split_code r
  rw [Fold91.next,DpBoot.embedded_length] at r
  change CodeAt p.image 0x53f8 _ at r
  obtain ⟨sh,mv2⟩ := split_code r
  rw [Fold91.next,Store.shared_length] at mv2
  change CodeAt p.image 0x5438 _ at mv2
  have hst : CodeAt p.image 0x4a68 startCode := CodeAt.sub rc 0 3 (by decide)
  have hlp : CodeAt p.image 0x4a74 loopCode := CodeAt.sub rc 3 14 (by decide)
  have hls : CodeAt p.image 0x4aac Winner.loadLShift := CodeAt.sub rc 17 11 (by decide)
  have hhd : CodeAt p.image 0x4ad8 Winner.loadHdr := CodeAt.sub rc 28 12 (by decide)
  have hsg : CodeAt p.image 0x4b08 Winner.stageCode := CodeAt.sub rc 40 10 (by decide)
  have hfr : CodeAt p.image 0x4b30 FreshRows.freshCode := CodeAt.sub rc 50 14 (by decide)
  have hsr : CodeAt p.image 0x4b68 FreshRows.searchCode := CodeAt.sub rc 64 26 (by decide)
  have hwr : CodeAt p.image 0x4bd0 Store.writeCode := CodeAt.sub rc 90 25 (by decide)
  have hms : CodeAt p.image 0x4c34 Store.missCode := CodeAt.sub rc 115 6 (by decide)
  have hcr : CodeAt p.image 0x4c4c Carry.sub := CodeAt.sub rc 121 57 (by decide)
  have hhs : CodeAt p.image 0x4d30 Winner.helperSub := CodeAt.sub rc 178 20 (by decide)
  have hcopy : CodeAt p.image 0x5470 Store.copyCode := by
    have hcp : (moved2.drop 14).take 6 = Store.copyCode := by rfl
    have sub := CodeAt.sub mv2 14 6 (by rw [moved2_length]; decide)
    rw [hcp] at sub; exact sub
  have slink : Store.Linked p := by
    refine ⟨⟨hls,hhd,hsg,hhs,htail⟩,hfr,hsr,hwr,hms,sh,hcopy,?_,?_,?_⟩
    · rw [h.yes]; exact ⟨0x2d28,rfl,by decide⟩
    · rw [h.no]; exact ⟨0x28fc,rfl,by decide⟩
    · intro k; rw [h.back]
      exact ⟨![0x1324,0x12e8,0x12ac] k,by fin_cases k <;> rfl,by fin_cases k <;> decide⟩
  have hp0 : CodeAt p.image 0x5020 moved1Paths := by
    have sub := CodeAt.sub mv1 168 24 (by rw [moved1_length])
    have eq : (moved1.drop 168).take 24 = moved1Paths := by decide +kernel
    rw [eq] at sub; exact sub
  have hp2h : CodeAt p.image 0x5438 moved2Head := by
    have sub := CodeAt.sub mv2 0 14 (by rw [moved2_length]; decide)
    have eq : (moved2.drop 0).take 14 = moved2Head := rfl
    rw [eq] at sub; simpa using sub
  have hp2t : CodeAt p.image 0x5488 moved2Tail := by
    have sub := CodeAt.sub mv2 20 13 (by rw [moved2_length])
    have eq : (moved2.drop 20).take 13 = moved2Tail := rfl
    rw [eq] at sub; exact sub
  have hslot : CodeAt p.image 0x4d80 moved1Slot := (split_code mv1).1
  exact ⟨hst,hlp,hcr,slink,⟨hslot,hp0,hp14,hp2h,hp2t⟩⟩

def frame (l : Fin 3) : List (Nat × Nat) :=
  [(0x1a038,0x1a048),(0x1a048+8*(l.val+1),0x1a050+8*(l.val+1))]

theorem loop_next (fit : p.Fits) (layout : Layout p) (hc : At p)
    (hp : s.pc = 0x4a74) (tag : s.getMem 0x1a040 = w (l.val + 1)) (hn : n < 26)
    (key : (parent l).val ≠ 3 → s.getReg .x20 = w (Retry.recordAt (l.val+1) n))
    (pair : PairAt s (w (Carry.base (parent l) n)) (htShape (l.val+1)) q) (dg : Mid.DigMem s gd) :
    ∃ t k c, k ≤ 62 ∧ c ≤ 77 ∧ Steps p.image s k c t ∧ t.pc = Starts.pc (Winner.layer l) ∧
      t.getReg .x3 = w (dataBase p.runtime) ∧ t.getReg .x18 = w (htTree l gd.pos.nat) ∧
      t.getMem 0x1a040 = w l.val ∧
      t.getMem 0x1a038 = w (auth0Strip (l.val+1) (sibling gd.pos (l.val+1) q)).2 ∧
      t.getMem (Carry.slot (parent l)) = s.getReg .x20 ∧ MemEqOutside (frame l) s t := by
  have hjc : CodeAt p.image 0x4a74 [0x1d8000ef#32] := CodeAt.sub hc.loop 0 1 (by decide)
  have hchk : CodeAt p.image 0x4a78 loopChk := CodeAt.sub hc.loop 1 2 (by decide)
  have hdec : CodeAt p.image 0x4a80 loopDec := CodeAt.sub hc.loop 3 5 (by decide)
  have hjls : CodeAt p.image 0x4a94 [0x018000ef#32] := CodeAt.sub hc.loop 8 1 (by decide)
  have hd4 : CodeAt p.image 0x4a98 (loopDisp.take 4) := CodeAt.sub hc.loop 9 4 (by decide)
  have hjr : CodeAt p.image 0x4aa8 [0x7ac30067#32] := CodeAt.sub hc.loop 13 1 (by decide)
  -- 1: jal ra, 0x4c4c
  have fjc : fetch p.image s = some (.base (.JAL .x1 0x1d8#21)) :=
    (CodeAt.fetch_at hjc 0 0x1d8000ef#32 rfl s (hp.trans (BitVec.add_zero _).symm)).trans rfl
  have s0 := Steps.of_jal_ra fjc
  set u0 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x1d8#21) with hu0
  have p0 : u0.pc = 0x4c4c := by rw [hu0]; change s.pc + signExtend21 0x1d8#21 = _; rw [hp]; rfl
  have ra0 : u0.getReg .x1 &&& ~~~1#64 = 0x4a78 := by rw [hu0,jal_getReg_x1,hp]; rfl
  have pair0 : PairAt u0 (w (Carry.base (parent l) n)) (htShape (l.val+1)) q :=
    Release.pair (s := s) (a := Carry.base (parent l) n) (b := Carry.base (parent l) n) (by omega) (fun _ _ => rfl) pair
  have dg0 : Mid.DigMem u0 gd := ⟨dg.pos,dg.leaf,dg.own0,dg.uLog,dg.leaves,dg.owners,dg.words⟩
  -- 2: Carry.sub_run
  obtain ⟨u1,kc,cc,hkc,hcc,s1,p1,u1_5,u1_cr,u1_slot,m1⟩ :=
    Carry.sub_run (l := parent l) hc.carry p0 tag hn
      (fun h => (jal_getReg_ne _ _ _ (by decide)).trans (key h)) pair0 dg0
  rw [ra0] at p1
  have u1_tag : u1.getMem 0x1a040 = w (l.val + 1) :=
    (m1 _ (by decide) (by fin_cases l <;> decide)).trans tag
  -- 3: loopChk
  have hobChk : loopChkBlk.res.obligs u1 := by
    simp only [Result.obligs,loopChkBlk.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u1_5]; decide
  have s2 := symRun_sound loopChkBlk hchk u1 p1 hobChk
  set u2 := loopChkBlk.res.toState u1 with hu2
  have r2 : RegsPreserved [.x6] u1 u2 := SymState.regsPreserved rfl u1 _
  have m2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have p2 : u2.pc = 0x4a80 := by
    simp only [hu2,Result.toState_pc,loopChkBlk.res,E.eval,CmpOp.eval,u1_5]
    change (if u1.getMem 0x1a040 == 0#64 then _ else _) = _
    rw [u1_tag]; fin_cases l <;> decide
  have u2_5 : u2.getReg .x5 = 0x1a000#64 := (r2 .x5 (by decide)).trans u1_5
  have u2_6 : u2.getReg .x6 = w (l.val + 1) := by
    simp only [hu2,Result.toState_getReg,loopChkBlk.res,RegFile.get,E.eval,u1_5]
    exact u1_tag
  -- 4: loopDec
  have hobDec : loopDecBlk.res.obligs u2 := by
    simp only [Result.obligs,loopDecBlk.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u2_5]; decide
  have s3 := symRun_sound loopDecBlk hdec u2 p2 hobDec
  set u3 := loopDecBlk.res.toState u2 with hu3
  have r3 : RegsPreserved [.x2,.x3,.x6] u2 u3 := SymState.regsPreserved rfl u2 _
  have p3 : u3.pc = 0x4a94 := rfl
  have u3_3 : u3.getReg .x3 = w 0xfd7940 := rfl
  have u3_tag : u3.getMem 0x1a040 = w l.val := by
    simp only [hu3,Result.toState_getMem,loopDecBlk.res,memEval,Addr.eval,E.eval,BinOp.eval,u2_5,u2_6]
    rw [if_pos (by decide)]; fin_cases l <;> decide
  have m3 : ∀ a, a ≠ 0x1a040 → u3.getMem a = u2.getMem a := by
    intro a ha
    have ha' : a ≠ 0x1a040#64 := ha
    simp only [hu3,Result.toState_getMem,loopDecBlk.res,memEval,Addr.eval,E.eval,u2_5]
    change (if a = 0x1a040#64 then _ else u2.getMem a) = _
    rw [if_neg ha']
  -- 5: jal ra, 0x4aac (loadLShift)
  have fjls : fetch p.image u3 = some (.base (.JAL .x1 0x18#21)) :=
    (CodeAt.fetch_at hjls 0 0x018000ef#32 rfl u3 (p3.trans (BitVec.add_zero _).symm)).trans rfl
  have s4 := Steps.of_jal_ra fjls
  set u4 := (u3.setReg .x1 (u3.pc + 4#64)).setPC (u3.pc + signExtend21 0x18#21) with hu4
  have p4 : u4.pc = 0x4aac := by rw [hu4]; change u3.pc + signExtend21 0x18#21 = _; rw [p3]; rfl
  have ra4 : u4.getReg .x1 &&& ~~~1#64 = 0x4a98 := by rw [hu4,jal_getReg_x1,p3]; rfl
  have u4_pos : u4.getMem 0x10e0 = w gd.pos.nat :=
    (m3 _ (by decide)).trans ((m2 _).trans ((m1 _ (by decide) (by fin_cases l <;> decide)).trans dg.pos))
  obtain ⟨u5,s5,p5,_,u5_5,_,u5_18,r5,m5⟩ := Winner.loadLShift_run hc.linked.winner.lshift p4 u3_tag u4_pos
  rw [ra4] at p5
  -- 6: loopDisp (4w + jalr)
  have s6 := symRun_sound loopDispBlk hd4 u5 p5 trivial
  set u6 := loopDispBlk.res.toState u5 with hu6
  have r6 : RegsPreserved [.x6,.x7] u5 u6 := SymState.regsPreserved rfl u5 _
  have m6 : ∀ a, u6.getMem a = u5.getMem a := SymState.memEq_of_nil rfl u5 _
  have u6_6 : u6.getReg .x6 = w (0x3000 + 60 * l.val) := by
    simp only [hu6,Result.toState_getReg,loopDispBlk.res,RegFile.get,E.eval,BinOp.eval,u5_5]
    fin_cases l <;> decide
  have fjr : fetch p.image u6 = some (.base (.JALR .x0 .x6 0x7ac#12)) :=
    (CodeAt.fetch_at hjr 0 0x7ac30067#32 rfl u6 (by rw [hu6,Result.toState_pc]; rfl)).trans rfl
  have s7 : Steps p.image u6 1 1 (u6.setPC ((u6.getReg .x6 + signExtend12 0x7ac#12) &&& ~~~1#64)) :=
    Steps.step fjr (by simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg]) (Steps.refl _)
  have pt : ((u6.getReg .x6 + signExtend12 0x7ac#12) &&& ~~~1#64) = Starts.pc (Winner.layer l) := by
    rw [u6_6]; fin_cases l <;> decide
  rw [pt] at s7
  set t := u6.setPC (Starts.pc (Winner.layer l)) with ht
  have allM : ∀ a, a ≠ 0x1a040 → a ≠ 0x1a038 → a ≠ Carry.slot (parent l) → t.getMem a = s.getMem a := by
    intro a h1 h2 h3
    exact (m6 a).trans ((m5 a).trans ((m3 a h1).trans ((m2 a).trans (m1 a h2 h3))))
  refine ⟨t,1+kc+2+5+1+11+4+1,1+cc+2+5+1+11+7+1,by omega,by omega,
    ((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7,rfl,
    ?_,(r6 .x18 (by decide)).trans u5_18,
    (m6 _).trans ((m5 _).trans u3_tag),
    (m6 _).trans ((m5 _).trans ((m3 _ (by decide)).trans ((m2 _).trans u1_cr))),
    (m6 _).trans ((m5 _).trans ((m3 _ (by fin_cases l <;> decide)).trans ((m2 _).trans u1_slot))),?_⟩
  · rw [data_addr fit layout]
    exact (r6 .x3 (by decide)).trans ((r5 .x3 (by decide)).trans ((jal_getReg_ne _ _ _ (by decide)).trans u3_3))
  · intro a ha
    simp [frame] at ha
    refine allM a ?_ ?_ ?_ <;> rintro rfl
    · change (106560 < _ ∨ _ ≤ 106560) ∧ _ at ha; omega
    · change (106552 < _ ∨ _ ≤ 106552) ∧ _ at ha; omega
    · have eq : (Carry.slot (parent l)).toNat = 0x1a048+8*(l.val+1) := by fin_cases l <;> rfl
      rw [eq] at ha; omega

theorem loop_done (hc : At p) (hp : s.pc = 0x4a74) (tag : s.getMem 0x1a040 = w 0)
    (hn : n < 26) (key : s.getReg .x20 = w (Retry.recordAt 0 n))
    (pair : PairAt s (w (Carry.base 0 n)) (htShape 0) q) (dg : Mid.DigMem s gd) :
    ∃ t k c, k ≤ 40 ∧ c ≤ 52 ∧ Steps p.image s k c t ∧ t.pc = 0x54bc ∧
      t.getMem 0x1a038 = w (auth0Strip 0 (sibling gd.pos 0 q)).2 ∧
      t.getMem (Carry.slot 0) = s.getReg .x20 ∧
      ∀ a, a ≠ 0x1a038 → a ≠ Carry.slot 0 → t.getMem a = s.getMem a := by
  have hjc : CodeAt p.image 0x4a74 [0x1d8000ef#32] := CodeAt.sub hc.loop 0 1 (by decide)
  have hchk : CodeAt p.image 0x4a78 loopChk := CodeAt.sub hc.loop 1 2 (by decide)
  have fjc : fetch p.image s = some (.base (.JAL .x1 0x1d8#21)) :=
    (CodeAt.fetch_at hjc 0 0x1d8000ef#32 rfl s (hp.trans (BitVec.add_zero _).symm)).trans rfl
  have s0 := Steps.of_jal_ra fjc
  set u0 := (s.setReg .x1 (s.pc + 4#64)).setPC (s.pc + signExtend21 0x1d8#21) with hu0
  have p0 : u0.pc = 0x4c4c := by rw [hu0]; change s.pc + signExtend21 0x1d8#21 = _; rw [hp]; rfl
  have ra0 : u0.getReg .x1 &&& ~~~1#64 = 0x4a78 := by rw [hu0,jal_getReg_x1,hp]; rfl
  have pair0 : PairAt u0 (w (Carry.base 0 n)) (htShape 0) q :=
    Release.pair (s := s) (a := Carry.base 0 n) (b := Carry.base 0 n) (by omega) (fun _ _ => rfl) pair
  have dg0 : Mid.DigMem u0 gd := ⟨dg.pos,dg.leaf,dg.own0,dg.uLog,dg.leaves,dg.owners,dg.words⟩
  obtain ⟨u1,kc,cc,hkc,hcc,s1,p1,u1_5,u1_cr,u1_slot,m1⟩ :=
    Carry.sub_run (l := 0) hc.carry p0 tag hn
      (fun _ => (jal_getReg_ne _ _ _ (by decide)).trans key) pair0 dg0
  rw [ra0] at p1
  have u1_tag : u1.getMem 0x1a040 = w 0 := (m1 _ (by decide) (by decide)).trans tag
  have hobChk : loopChkBlk.res.obligs u1 := by
    simp only [Result.obligs,loopChkBlk.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,u1_5]; decide
  have s2 := symRun_sound loopChkBlk hchk u1 p1 hobChk
  set u2 := loopChkBlk.res.toState u1 with hu2
  have m2 : ∀ a, u2.getMem a = u1.getMem a := SymState.memEq_of_nil rfl u1 _
  have p2 : u2.pc = 0x54bc := by
    simp only [hu2,Result.toState_pc,loopChkBlk.res,E.eval,CmpOp.eval,u1_5]
    change (if u1.getMem 0x1a040 == 0#64 then _ else _) = _
    rw [u1_tag]; decide
  exact ⟨u2,1+kc+2,1+cc+2,by omega,by omega,(s0.trans s1).trans s2,p2,
    (m2 _).trans u1_cr,(m2 _).trans u1_slot,fun a h1 h2 => (m2 a).trans (m1 a h1 h2)⟩

def budget (l : Fin 3) := 65 + Store.budget l
def charge (l : Fin 3) := SFit.fresh l + Sr.UO.Retry.Lower.price (Winner.layer l) + 80

def result (l : Fin 3) (gd : PairedVerify.Item) (j : Nat) (cache : PrefixCache)
    (t : MachineState) : Store.Answer → Prop
  | none => t.pc = Resume.exitPC 0x45cc (l.val+1) ∧ Resume.Pending t j cache
  | some (win,active,c) =>
    t.pc = 0x4a74 ∧ t.getMem 0x1a040 = w l.val ∧
    Resume.Pending t j c ∧ (∀ k < l.val, (Retry.wins k c.wins).length ≤ j) ∧
    (∃ i < 26, t.getReg .x20 = w (Retry.recordAt l i) ∧ Retry.WinAt t l i (htTree l gd.pos.nat) win) ∧
    Fold91.Trace.Recorded (Winner.layer l) (gd.pos.leafAt l) active t

structure Done (p : Parts) (l : Fin 3) (gd : PairedVerify.Item) (sk : SecretKey) (msg : Message)
    (top : Scheme.Top) (x : BitVec 256) (fuel i j : Nat) (cache : PrefixCache)
    (s t : MachineState) (y : Store.Answer) (c : ExecCost) : Prop where
  cycles : c.cycles ≤ charge l
  mem : MemEqOutside (frame l ++ Store.effects l cache) s t
  checkpoint : Resume.Saved p t sk msg top x fuel i j gd.pos
  digest : Mid.DigMem t gd
  slot : t.getMem (Carry.slot (parent l)) = s.getReg .x20
  out : result l gd j cache t y
  valid : ∀ win active c, y = some (win,active,c) → Range.Valid active

theorem slot_keep (a : Store.Ready s j l cache) (cap : j ≤ REJ_CAP)
    (mem : MemEqOutside (Store.effects l cache) s t) :
    t.getMem (Carry.slot (parent l)) = s.getMem (Carry.slot (parent l)) := by
  have n := a.2 l le_rfl
  change j ≤ 25 at cap
  obtain ⟨lo,sep,_,_⟩ := Store.bounds l (show (Retry.wins l cache.wins).length < 26 by omega)
  have := FreshRows.slab_room l
  have ne : l.val ≠ 3 := by omega
  apply mem
  rw [show (Carry.slot (parent l)).toNat = 0x1a048+8*(l.val+1) by fin_cases l <;> rfl]
  simp [Store.effects,FreshRows.workFrame,SFit.treeFrame,ne,FreshRows.searchFrame,Store.frame,Store.count]
  omega

theorem run_loop (fit : p.Fits) (layout : Layout p) (hc : At p) (cap : j ≤ REJ_CAP)
    (hp : s.pc = 0x4a74) (tag : s.getMem 0x1a040 = w (l.val + 1)) (hn : n < 26)
    (key : (parent l).val ≠ 3 → s.getReg .x20 = w (Retry.recordAt (l.val+1) n))
    (pair : PairAt s (w (Carry.base (parent l) n)) (htShape (l.val+1)) q)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos) (dg : Mid.DigMem s gd)
    (a : Store.Ready s j l cache) :
    SimRun p.image s (pairedTreeS (againU fullUP) (skSeedOf sk) gd.pos l
      (sibling gd.pos (l.val+1) q) cache) (budget l) (Done p l gd sk msg top x fuel i j cache s) := by
  obtain ⟨b,kb,cb,hkb,hcb,sb,pb,gp,tr,tag',carry,slot,mem⟩ := loop_next fit layout hc hp tag hn key pair dg
  have checkpoint := sv.keep (t := b) fit (by intro z hz; apply mem; simp [frame]; omega)
  have dg' := Winner.digest_keep (t := b) dg (by intro z lo hi; apply mem; simp [frame]; omega)
  have live : Store.Ready b j l cache :=
    ⟨⟨a.1.prefixAt.keep (by intro z hz; apply mem; rw [bv_ofNat_toNat_of_lt (by omega)]; simp [frame]; omega),
      a.1.one,a.1.zero⟩,a.2⟩
  have call := Store.signTree_run fit hc.linked cap pb gp tr tag' checkpoint dg' live _ carry
  have checked := call.inv (Range.selected _ _ _ _ _ _)
  refine (SimRun.steps_then sb checked).conseq (by unfold budget; omega) ?_
  rintro t y _ ⟨c,⟨h,valid⟩,_,rfl⟩ _
  refine ⟨?_,?_,h.checkpoint,h.digest,(slot_keep live cap h.frame).trans slot,h.out,valid⟩
  · have := h.cycles; simp only [charge,ExecCost.add]; omega
  · intro z hz
    rw [List.forall_mem_append] at hz
    exact (h.frame z hz.2).trans (mem z hz.1)

theorem run_start (fit : p.Fits) (layout : Layout p) (hc : At p) (cap : j ≤ REJ_CAP)
    (hp : s.pc = 0x4a68) (pair : PairAt s (w (Carry.base 3 0)) (htShape 3) q)
    (sv : Resume.Saved p s sk msg top x fuel i j gd.pos) (dg : Mid.DigMem s gd)
    (a : Store.Ready s j 2 cache) :
    SimRun p.image s (pairedTreeS (againU fullUP) (skSeedOf sk) gd.pos 2
      (sibling gd.pos 3 q) cache) (budget 2) (Done p 2 gd sk msg top x fuel i j cache s) := by
  have st0 := symRun_sound startBlk hc.start s hp (by simp only [Result.obligs,startBlk.res,Oblig.all])
  set v0 := startBlk.res.toState s with hv0
  have r0 : RegsPreserved [.x5,.x6] s v0 := SymState.regsPreserved rfl s _
  have m0 : ∀ z, z ≠ 0x1a040 → v0.getMem z = s.getMem z := by
    intro z hz
    have hz' : z ≠ 0x1a040#64 := hz
    simp only [hv0,Result.toState_getMem,startBlk.res,memEval,Addr.eval,E.eval,hz',if_false]
  have v0_tag : v0.getMem 0x1a040 = w 3 := rfl
  have h1a : (0x1a040 : Word).toNat = 0x1a040 := rfl
  have pair0 : PairAt v0 (w (Carry.base 3 0)) (htShape 3) q := by
    refine Release.pair (s := s) (a := Carry.base 3 0) (b := Carry.base 3 0) (by decide) ?_ pair
    intro k hk; apply m0; rintro h
    have := congrArg BitVec.toNat h
    have hk' : k < 4096 := hk
    change (BitVec.ofNat 64 (0x20000 + 8 * k)).toNat = (0x1a040 : Word).toNat at this
    rw [bv_ofNat_toNat_of_lt (by omega),h1a] at this; omega
  have sv0 := sv.keep (t := v0) fit (fun z hz => m0 z (by rintro rfl; rw [h1a] at hz; omega))
  have dg0 := Winner.digest_keep (t := v0) dg (fun z lo hi => m0 z (by rintro rfl; rw [h1a] at hi; omega))
  have a0 : Store.Ready v0 j 2 cache :=
    ⟨⟨a.1.prefixAt.keep (fun z hz => m0 _ (by intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega),h1a] at this; omega)),
      a.1.one,a.1.zero⟩,a.2⟩
  obtain ⟨b,kb,cb,hkb,hcb,sb,pb,gp,tr,tag',carry,slot,mem⟩ :=
    loop_next (l := 2) (n := 0) fit layout hc rfl v0_tag (by decide) (fun h => False.elim (h rfl)) pair0 dg0
  have checkpoint := sv0.keep (t := b) fit (by intro z hz; apply mem; simp [frame]; omega)
  have dg' := Winner.digest_keep (t := b) dg0 (by intro z lo hi; apply mem; simp [frame]; omega)
  have live : Store.Ready b j 2 cache :=
    ⟨⟨a0.1.prefixAt.keep (by intro z hz; apply mem; rw [bv_ofNat_toNat_of_lt (by omega)]; simp [frame]; omega),
      a0.1.one,a0.1.zero⟩,a0.2⟩
  have call := Store.signTree_run fit hc.linked cap pb gp tr tag' checkpoint dg' live _ carry
  have checked := call.inv (Range.selected _ _ _ _ _ _)
  refine (SimRun.steps_then (st0.trans sb) checked).conseq (by unfold budget; simp only [startBlk.res]; omega) ?_
  rintro t y _ ⟨c,⟨h,valid⟩,_,rfl⟩ _
  refine ⟨?_,?_,h.checkpoint,h.digest,
    (slot_keep live cap h.frame).trans (slot.trans (r0 .x20 (by decide))),h.out,valid⟩
  · have := h.cycles; simp only [charge,ExecCost.add,startBlk.res]; omega
  · intro z hz
    rw [List.forall_mem_append] at hz
    have hneq : z ≠ 0x1a040 := by rintro rfl; have := hz.1; simp [frame] at this
    exact (h.frame z hz.2).trans ((mem z hz.1).trans (m0 z hneq))

open OracleComp OracleSpec StrideRun
abbrev Outcome := PrefixCache ⊕ Sig

def post (p : Parts) (gd : PairedVerify.Item) (sk : SecretKey) (msg : Message)
    (top : Scheme.Top) (x : BitVec 256) (fuel i j bill : Nat)
    (t : MachineState) (y : Outcome) (c : ExecCost) :=
  c.cycles ≤ bill ∧ match y with
    | .inr sig => Loop.Done p.image t (some sig)
    | .inl cache' =>
      ∃ l < 4, ∃ prev, cache' = prev.mark gd.pos l ∧ t.pc = Resume.exitPC 0x45cc l ∧
        Resume.Saved p t sk msg top x fuel i j gd.pos ∧ Resume.Pending t j prev

theorem row_then {steps bill : Nat} {f : Store.Answer → OracleComp HashSpec Outcome}
    (call : SimRun p.image s (pairedTreeS (againU fullUP) (skSeedOf sk) gd.pos l
      (sibling gd.pos (l.val+1) q) cache) (budget l) (Done p l gd sk msg top x fuel i j cache s))
    (fail : f none = pure (.inl (cache.mark gd.pos (l.val+1))))
    (work : ∀ t win active c k, Done p l gd sk msg top x fuel i j cache s t
      (some (win,active,c)) k →
      SimRun p.image t (f (some (win,active,c))) steps (post p gd sk msg top x fuel i j bill)) :
    SimRun p.image s (pairedTreeS (againU fullUP) (skSeedOf sk) gd.pos l
      (sibling gd.pos (l.val+1) q) cache >>= f) (budget l+steps)
      (post p gd sk msg top x fuel i j (charge l+bill)) := by
  refine SimRun.bind_flat call ?_
  intro t y k h _
  have bound := h.cycles
  match y with
  | none =>
    rw [fail]
    refine (SimRun.of_steps_val _ (Steps.refl _)).conseq (Nat.zero_le _) ?_
    rintro _ _ _ ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simp only [ExecCost.add]; omega,l.val+1,by omega,cache,rfl,
      h.out.1,h.checkpoint,h.out.2⟩
  | some (win,active,c) =>
    refine (work t win active c k h).conseq le_rfl ?_
    rintro u z a ⟨bound',out⟩ _
    exact ⟨Nat.add_le_add bound bound',out⟩

theorem descend {r : Fin 3} (hr : l.val = r.val+1)
    {w' : Selected} {act : Active} {nextCache : PrefixCache} {cost : ExecCost}
    (fit : p.Fits) (layout : Layout p) (hc : At p) (cap : j ≤ REJ_CAP)
    (h : Done p l gd sk msg top x fuel i j cache s t (some (w',act,nextCache)) cost) :
    SimRun p.image t (pairedTreeS (againU fullUP) (skSeedOf sk) gd.pos r
      (sibling gd.pos (r.val+1) w'.pair) nextCache) (budget r)
      (Done p r gd sk msg top x fuel i j nextCache t) := by
  obtain ⟨pos,tag,ready,bounds,⟨idx,hi,ptr,win⟩,_⟩ := h.out
  refine run_loop fit layout hc cap pos (by rw [← hr]; exact tag) hi (fun _ => ?_) ?_ h.checkpoint h.digest
    ⟨ready,fun k hk => bounds k (by omega)⟩
  · rw [← hr]; exact ptr
  · have ne : (parent r).val ≠ 3 := by change r.val+1 ≠ 3; omega
    rw [Carry.base,if_neg ne,show (parent r).val = r.val+1 from rfl,← hr]
    exact win.pair

def last (sk : SecretKey) (top : Scheme.Top) (x : BitVec 256) (i : Nat)
    (gd : PairedVerify.Item) (c : PrefixCache) (w2 w1 w0 : Selected) (a2 a1 a0 : Active) :
    OracleComp HashSpec Outcome := do
  let some (f,d0) ← pairedOffer (againU fullUP) (skSeedOf sk) gd (sibling gd.pos 0 w0.pair)
    | return .inl (c.mark gd.pos 0)
  let o3 ← signTopM (skSeedOf sk) top gd.pos w2.word
  let os := [PairedVerify.NewRow.openLayer gd.pos 0 w0 a0 d0,PairedVerify.NewRow.openLayer gd.pos 1 w1 a1 w0.word,
    PairedVerify.NewRow.openLayer gd.pos 2 w2 a2 w1.word,o3]
  return .inr (encodeSig (mkSig (saltAt (saltSeed x) i) gd.pos f fun k => os.getD k o3))

def left := SG_TRY - 730 - budget 2 - budget 1 - budget 0 - 40
def remaining := SG_TRY - 730 - charge 2 - charge 1 - charge 0 - 52

theorem prices : budget 2+(budget 1+(budget 0+(40+left))) ≤ SG_TRY-730 ∧
    charge 2+(charge 1+(charge 0+(52+remaining))) ≤ SG_TRY-730 := by
  constructor <;> decide

def Finish (p : Parts) : Prop :=
  ∀ {sk msg top x fuel i j gd} {w2 w1 w0 : Selected} {a2 a1 a0 : Active}
    {s u v b t : MachineState} {cache c2 c1 c0 : PrefixCache} {k2 k1 k0},
    CacheRange top.cache → i+fuel = M_FTS → j ≤ REJ_CAP →
    Done p 2 gd sk msg top x fuel i j cache s u (some (w2,a2,c2)) k2 →
    Done p 1 gd sk msg top x fuel i j c2 u v (some (w1,a1,c1)) k1 →
    Done p 0 gd sk msg top x fuel i j c1 v b (some (w0,a0,c0)) k0 →
    t.pc = 0x54bc → t.getMem 0x1a038 = w (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2 →
    t.getMem (Carry.slot 0) = b.getReg .x20 →
    (∀ a, a ≠ 0x1a038 → a ≠ Carry.slot 0 → t.getMem a = b.getMem a) →
    SimRun p.image t (last sk top x i gd c0 w2 w1 w0 a2 a1 a0) left
      (post p gd sk msg top x fuel i j remaining)

theorem trees (fit : p.Fits) (layout : Layout p) (hc : At p) (work : Finish p) :
    Resume.Trees p 0x45cc := by
  intro sk msg top x fuel i j cache s gd range total cap hp sv pref dig _ _ fail
  have ready : Store.Ready s j 2 cache :=
    ⟨Resume.Pending.start pref cap,fun k hk => (pref.win k (by omega)).1⟩
  have first := run_start (gd := gd) (q := top.pair) fit layout hc cap hp sv.heap sv dig ready
  unfold pairedAttempt
  rw [if_neg (by simp [fail])]
  refine SimRun.conseq (P₁ := post p gd sk msg top x (fuel+1) i j
    (charge 2+(charge 1+(charge 0+(52+remaining))))) ?_ prices.1
    (fun _ _ _ h _ => ⟨h.1.trans prices.2,h.2⟩)
  refine row_then first rfl ?_
  intro u w2 a2 c2 k2 d2
  refine row_then (descend rfl fit layout hc cap d2) rfl ?_
  intro v w1 a1 c1 k1 d1
  refine row_then (descend rfl fit layout hc cap d1) rfl ?_
  intro b w0 a0 c0 k0 d0
  obtain ⟨pos,tag0,_,_,⟨idx,hi,key,win⟩,_⟩ := d0.out
  obtain ⟨t,kt,ct,hkt,hct,st,pt,val,ptr,mem⟩ :=
    loop_done (q := w0.pair) hc pos tag0 hi key win.pair d0.digest
  have lastRun := work range total cap d2 d1 d0 pt val ptr mem
  refine (SimRun.steps_then st lastRun).conseq (by omega) ?_
  rintro _ _ _ ⟨z,⟨bound,out⟩,_,rfl⟩ _
  exact ⟨Nat.add_le_add hct bound,out⟩

open Retry (WinAt heap recordAt wins)

structure Held (l : Fin 3) (gd : PairedVerify.Item) (win : Selected) (active : Active)
    (s : MachineState) (ptr : Word) : Prop where
  record : ∃ k < 26, ptr = w (recordAt l k) ∧ WinAt s l k (htTree l gd.pos.nat) win
  trace : Fold91.Trace.Recorded (Winner.layer l) (gd.pos.leafAt l) active s
  valid : Range.Valid active

variable {r : Fin 3} {win : Selected} {active : Active} {ptr : Word}

theorem Held.keep (h : Held r gd win active s ptr)
    (slab : ∀ a : Word, SFit.activeBase r ≤ a.toNat → a.toNat < SFit.activeBase (r.val+1) →
      t.getMem a = s.getMem a)
    (cells : ∀ k < 26, ∀ a : Word, (heap r k ≤ a.toNat ∧ a.toNat < heap r k+8*Release.words r) ∨
      (recordAt r k ≤ a.toNat ∧ a.toNat < recordAt r k+256) → t.getMem a = s.getMem a) :
    Held r gd win active t ptr := by
  obtain ⟨⟨k,hk,eq,h⟩,trace,valid⟩ := h
  obtain ⟨_,sep,up,_,_,len⟩ := Store.bounds r hk
  have key (d : Nat) (hd : d ≤ 22) :
      Retry.cell t (recordAt r k+8*d) = Retry.cell s (recordAt r k+8*d) := by
    apply cells k hk
    rw [bv_ofNat_toNat_of_lt (by omega)]
    right; omega
  refine ⟨⟨k,hk,eq,h.bound,(key 0 (by decide)).trans h.key,?_,h.size,
    fun j hj => ⟨(h.digit j hj).1,(key (1+j) (by omega)).trans (h.digit j hj).2⟩⟩,
    FreshRows.recorded_keep slab trace,valid⟩
  refine Release.pair (a := heap r k) (b := heap r k) (s := s) (by omega) ?_ h.pair
  intro d hd
  apply cells k hk
  rw [bv_ofNat_toNat_of_lt (by omega)]
  left; omega

theorem upper_frame (hr : l.val < r.val) (hk : n < 26) {m : Nat} (hm : m < 26)
    (a : Word) (ha : (heap r m ≤ a.toNat ∧ a.toNat < heap r m+8*Release.words r) ∨
      (recordAt r m ≤ a.toNat ∧ a.toNat < recordAt r m+256)) :
    ∀ x ∈ Store.frame l n, a.toNat < x.1 ∨ x.2 ≤ a.toNat := by
  have range (d : Fin 3) (k : Nat) :
      Retry.base k ≤ heap d k ∧ heap d k + 8*Release.words d ≤ Retry.base k + 0x20000 := by
    fin_cases d <;> simp [heap,Release.words,htHeight]
  have low := range r m
  have new := range l n
  have sep : heap l n + 8*Release.words l ≤ heap r m ∨
      heap r m + 8*Release.words r ≤ heap l n := by
    rcases lt_trichotomy m n with lt | eq | gt
    · have := Retry.separate lt
      unfold Retry.base SFit.retry at *
      omega
    · subst m
      fin_cases l <;> fin_cases r <;> first | contradiction | simp [heap,Release.words,htHeight]
    · have := Retry.separate gt
      unfold Retry.base SFit.retry at *
      omega
  simp [Store.frame,Store.count]
  unfold recordAt Retry.base SFit.retry at ha low new ⊢
  omega

variable {cost : ExecCost} {w' : Selected} {act : Active} {c : PrefixCache}

theorem Done.upper (h : Done p l gd sk msg top x fuel i j cache s t (some (w',act,c)) cost)
    (hr : l.val < r.val) (hn : (wins l cache.wins).length < 26)
    (old : Held r gd win active s ptr) : Held r gd win active t ptr := by
  have a := FreshRows.slab_room l
  have b := FreshRows.slab_room r
  have ne : l.val ≠ 3 := by omega
  apply old.keep
  · intro z lo hi
    have order : SFit.activeBase (l.val+1) ≤ SFit.activeBase r := by
      fin_cases l <;> fin_cases r <;> first | contradiction | decide
    obtain ⟨ll,lr,_,_⟩ := Store.bounds l hn
    apply h.mem
    simp [frame,Store.effects,FreshRows.workFrame,SFit.treeFrame,ne,FreshRows.searchFrame,
      Store.frame,Store.count]
    omega
  · intro k hk z hz
    obtain ⟨ll,lr,lim,_⟩ := Store.bounds r hk
    have fr := upper_frame hr hn hk z hz
    apply h.mem
    simp only [Store.effects,List.forall_mem_append]
    refine ⟨?_,⟨?_,?_⟩,fr⟩ <;>
      simp [frame,FreshRows.workFrame,SFit.treeFrame,ne,FreshRows.searchFrame] <;> omega

theorem Done.own (h : Done p l gd sk msg top x fuel i j cache s t (some (w',act,c)) cost) :
    Held l gd w' act t (t.getReg .x20) := ⟨h.out.2.2.2.2.1,h.out.2.2.2.2.2,h.valid _ _ _ rfl⟩

theorem Done.slot_keep (h : Done p 0 gd sk msg top x fuel i j cache s t (some (w',act,c)) cost)
    (hn : (wins 0 cache.wins).length < 26) :
    t.getMem (Carry.slot 2) = s.getMem (Carry.slot 2) := by
  obtain ⟨ll,lr,_,_⟩ := Store.bounds 0 hn
  apply h.mem
  simp [frame,Store.effects,FreshRows.workFrame,SFit.treeFrame,FreshRows.searchFrame,
    SFit.activeBase,Store.frame,Store.count,Carry.slot,w] at *
  omega

theorem Held.final (h : Held r gd win active s ptr)
    (mem : ∀ a, a ≠ 0x1a038 → a ≠ Carry.slot 0 → t.getMem a = s.getMem a) :
    Held r gd win active t ptr := by
  have := FreshRows.slab_room r
  apply h.keep
  · intro a lo hi
    apply mem <;> rintro rfl <;> fin_cases r <;> revert lo <;> decide
  · intro k hk a ha
    obtain ⟨ll,lr,_,_⟩ := Store.bounds r hk
    apply mem <;> rintro rfl <;> simp [Carry.slot,w] at ha <;> omega

structure Input (p : Parts) (gd : PairedVerify.Item) (sk : SecretKey) (msg : Message) (top : Scheme.Top)
    (x : BitVec 256) (fuel i j : Nat) (c : PrefixCache)
    (w2 w1 w0 : Selected) (a2 a1 a0 : Active) (t : MachineState) : Prop where
  pc : t.pc = 0x54bc
  saved : Resume.Saved p t sk msg top x fuel i j gd.pos
  pending : Resume.Pending t j c
  digest : Mid.DigMem t gd
  two : Held 2 gd w2 a2 t (t.getMem (Carry.slot 2))
  one : Held 1 gd w1 a1 t (t.getMem (Carry.slot 1))
  zero : Held 0 gd w0 a0 t (t.getMem (Carry.slot 0))
  carry : t.getMem 0x1a038 = w (auth0Strip 0 (sibling gd.pos 0 w0.pair)).2

def Suffix (p : Parts) : Prop :=
  ∀ {sk msg top x fuel i j gd c w2 w1 w0 a2 a1 a0 t},
    CacheRange top.cache → i+fuel = M_FTS → j ≤ REJ_CAP →
    Input p gd sk msg top x fuel i j c w2 w1 w0 a2 a1 a0 t →
    SimRun p.image t (last sk top x i gd c w2 w1 w0 a2 a1 a0) left
      (post p gd sk msg top x fuel i j remaining)

theorem finish_of_suffix (fit : p.Fits) (work : Suffix p) : Finish p := by
  intro sk msg top x fuel i j gd w2 w1 w0 a2 a1 a0 s u v b t cache c2 c1 c0 k2 k1 k0
    range total cap d2 d1 d0 pt val ptr mem
  have cap' : j ≤ 25 := cap
  have n1 : (wins 1 c2.wins).length < 26 := lt_of_le_of_lt (d2.out.2.2.2.1 1 (by decide)) (by omega)
  have n0 : (wins 0 c1.wins).length < 26 := lt_of_le_of_lt (d1.out.2.2.2.1 0 (by decide)) (by omega)
  have old := d0.out.2.2.1
  have slot : (Carry.slot 0).toNat = 0x1a048 := rfl
  have low : (0x1a038 : Word).toNat = 0x1a038 := rfl
  refine work range total cap ⟨pt,d0.checkpoint.keep fit ?_,⟨old.prefixAt.keep ?_,old.one,old.zero⟩,
    Winner.digest_keep d0.digest ?_,?_,?_,?_,val⟩
  · intro a ha
    apply mem <;> rintro rfl <;> omega
  · intro a ha
    apply mem <;> intro e <;> apply congrArg BitVec.toNat at e <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] at e <;> omega
  · intro a lo hi
    apply mem <;> rintro rfl <;> omega
  · rw [mem _ (by decide) (by decide),d0.slot_keep n0]
    change Held 2 gd w2 a2 t (v.getMem (Carry.slot (parent 1)))
    rw [d1.slot]
    exact (d0.upper (by decide) n0 (d1.upper (by decide) n1 d2.own)).final mem
  · rw [mem _ (by decide) (by decide)]
    change Held 1 gd w1 a1 t (b.getMem (Carry.slot (parent 0)))
    rw [d0.slot]
    exact (d0.upper (by decide) n0 d1.own).final mem
  · rw [ptr]
    exact d0.own.final mem

open ShrincsGolfCandidate.S2795 (Node)
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)

open ShrincsGolfCandidate.S2795 (Node)
open ShrincsGolfCandidate.S2795.Wire (wireHWots)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
def ZeroWord (ds : List Nat) : Prop :=
  ds.length = 21 ∧ S54F.Row.SelectorClip.r.Valid (fun i => ds.getD i 0) ∧ ds.sum = 448
theorem zero_ok {cr : Nat} {a : BitVec 256} (h : PairedVerify.choose0 cr a = true) :
    ZeroWord ((HT0.checked cr a).getD []) := by
  have ha := PairedVerify.check0 h
  rw [Bud.payload_checked] at ha
  have v := HT0.check_ok a _ cr ha.1
  exact ⟨v.1,v.2.1,v.2.2.1⟩
theorem map_word (ctx : Ctx) (cr : Nat) (tree : Tr) (k : Nat) (openPair : VT × VT → FtsOut) :
    PathInv (fun y => ∀ f ds, y = some (f,ds) → ZeroWord ds)
      (fullUP ctx (PairedVerify.choose0 cr) tree k >>= fun y =>
        pure (y.map fun v => (openPair v.1, (HT0.checked cr v.2).getD []))) :=
  (Store.full_acc _ _ _ _).bind fun y h => by
    rintro f ds e
    cases y with
    | none => cases e
    | some v =>
      cases e
      exact zero_ok (h v.1 v.2 rfl)
theorem fts_inv (seed : BitVec 128) (gd : PairedVerify.Item) (sib : Node) :
    PathInv (fun y => ∀ f ds, y = some (f,ds) → ZeroWord ds)
      (pairedOffer fullUP seed gd sib) := by
  unfold pairedOffer
  refine (Out.all _).bind ?_
  rintro ⟨tops,g,eds⟩ _
  exact map_word _ _ _ _ (fun q => openFts (PairedVerify.old gd) q g eds)
end ShrincsGolfCandidate.S2769.Machine.Survive.Loop.Row
