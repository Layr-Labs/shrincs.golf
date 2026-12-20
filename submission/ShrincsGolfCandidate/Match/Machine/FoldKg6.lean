-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's keygen fs cut from PR 1029 (b9562a43)): this file is RKursatV's PR 1029 version.
-- Modified 2026-12-18 (Yukon, keygen fs): the keygen fold set-up builds x12 and x22 from x26 and x19 with one addi each; keygen PCs from 0x15ac on move down by 8 (-8 B).
-- Source: RKursatV, public shrincs.golf PR 998 (submission 61aa268a): key generator; taken unchanged apart from this line.
-- Added 2026-12-17 (Yukon, keygen v6): the two keygen chain headers share one head; bit 2 of the call base x8 picks the plain or the absorbing loop.
import ShrincsGolfCandidate.Match.Machine.FoldKg5
/-! Keygen-only generation body with one header head.
The leaf of `FoldKg5` is unchanged except for two constants: the call offset and the step of
`x8` after chain 12.
- The absorbing entry (`0x16a0`) steps `x17` and falls into the plain entry (`0x16a4`):
  `x10 = x26`, the three start loads, the source step, the count and the field header. An
  absorbing chain loads `x10` before it reads it, so the extra `x10 = x26` is dead there.
- `andi x6,x8,4 ; bne x6,x0` then picks the loop. The plain calls run with `x8 = 0x160c` (bit 2
  set); after chain 12, `x8` drops by 4 to `0x1608`, so the same call reaches the absorbing entry.
- Both loops and their returns are the ones of `FoldRun`, unchanged. -/

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Fold (foldA foldM)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2795.Machine.LeafHashSpecs

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

namespace Survive.Fold91
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

variable {image : Image} {base : Word} {tab : Nat}

/-! ### Chain invariant -/

/-- The call base while chain `c` runs: `jalr x4,0x98(x8)` reaches the plain entry up to chain 12,
then the absorbing one, 4 bytes lower. -/
def kgBase6 (c : Nat) : Word := if c < 13 then 0x160c#64 else 0x1608#64

structure At6 (tab tree lf src dst : Nat) (x : S54F.Sends) (c : Nat) (v : S54F.Table)
    (s : MachineState) : Prop where
  gen : GenAtBase tab 3 tree lf src dst x c v (fix5 src lf dst s)
  x8 : s.getReg .x8 = kgBase6 c
  x9 : s.getReg .x9 = BitVec.ofNat 64 (dst+24*(c-19))
  x14 : c < 19 → s.getReg .x14 = BitVec.ofNat 64 (pairA (pairIndex (row91 3) c))
  x15 : s.getReg .x15 = kgEnd5 dst c
  x21 : s.getReg .x21 = BitVec.ofNat 64 (src+24*c)
  x24 : s.getReg .x24 = packHdr0 0 KIND_F_HT 3 lf c 0 0
  x31 : s.getReg .x31 = 0x10000000#64
  x17 : (row91 3).plain ≤ c → s.getReg .x17 + 340#64 = pointerBase tab 3 c 42

/-! ### Code -/

/-- The entry of chain kind `p`: plain `0x16a4`, absorbing `0x16a0`. -/
def kgTarget6 (p : Bool) : Word := if p then 0x16a4#64 else 0x16a0#64
/-- The loop of chain kind `p` behind the shared head. -/
def kgLoop6 (p : Bool) : Word := if p then 0x1728#64 else 0x16cc#64

/-- `jalr x4,0x98(x8)` -/
def callW6 : BitVec 32 := 0x09840267#32
/-- After chain 12: the next pair, the table pointer, the end of the absorbing pairs,
`addi x8,x8,-4` (the absorbing entry), back to the loop. -/
def midCode6 : List (BitVec 32) :=
  [0x04870713#32,0xf54b8893#32,0x2d0b0793#32,0xffc40413#32,0xf9dff06f#32]
/-- `addi x17,x17,340`, the absorbing entry only. -/
def preHead6 : BitVec 32 := 0x15488893#32
/-- `addi x10,x26,0`, the three start loads, the source step, the count, the field header,
`andi x6,x8,4 ; bne x6,x0,96` (to the plain loop). -/
def headCode6 : List (BitVec 32) :=
  [0x000d0513#32,0x000abe03#32,0x008abe83#32,0x010abf03#32,0x018a8a93#32,0x02a00813#32,
   0x000c0693#32,0x01fc0c33#32,0x00447313#32,0x06031063#32]
def leafCode6 : List (BitVec 32) :=
  setup5 ++ ([callW6] ++ evenCode ++ [callW6] ++ oddCode ++ [bnePair5]) ++ pick5 ++
  ([callW6] ++ evenCode ++ midCode6) ++ [rootEnd5] ++ ([callW6] ++ rootCode4 ++ [bneRoot5])

theorem leaf_length6 : leafCode6.length = 36 := by decide +kernel

def KgCallOK6 (c : Nat) : Prop :=
  (kgBase6 c + signExtend12 152#12) &&& ~~~1#64 = kgTarget6 (plainAt 3 c) ∧
  (kgSite5 c + 4#64) &&& ~~~1#64 = kgSite5 c + 4#64 ∧
  (leafCode6.drop (idx5 c)).take 1 = [callW6] ∧
  kgLeaf5 + BitVec.ofNat 64 (4*idx5 c) = kgSite5 c ∧ idx5 c + 1 ≤ leafCode6.length

instance (c : Nat) : Decidable (KgCallOK6 c) := by unfold KgCallOK6; infer_instance

theorem kg_checked6 (c : Nat) (hc : c < 22) : KgCallOK6 c := by
  have all : ∀ b : Fin 22, KgCallOK6 b.val := by decide +kernel
  exact all ⟨c,hc⟩

theorem sub_at6 (h : CodeAt image kgLeaf5 leafCode6) (i n : Nat) {pc : Word}
    {code : List (BitVec 32)}
    (e : (leafCode6.drop i).take n = code ∧ kgLeaf5 + BitVec.ofNat 64 (4*i) = pc ∧
      i + n ≤ leafCode6.length) :
    CodeAt image pc code := by
  obtain ⟨e1,e2,e3⟩ := e
  have := CodeAt.sub h i n e3
  rwa [e1,e2] at this

theorem call_at6 (h : CodeAt image kgLeaf5 leafCode6) (c : Nat) (hc : c < 22) :
    CodeAt image (kgSite5 c) [callW6] := by
  obtain ⟨_,_,e1,e2,e3⟩ := kg_checked6 c hc
  exact sub_at6 h (idx5 c) 1 ⟨e1,e2,e3⟩

structure KgHdrs6 (im : Image) : Prop where
  pre : CodeAt im 0x16a0#64 [preHead6]
  head : CodeAt im 0x16a4#64 headCode6
  body : ∀ p : Bool, CodeAt im (kgLoop6 p) (loopCode p ++ kgRet)

/-! ### Small steps -/

/-! ### The call and the header -/

/-! ### Header blocks -/

shrincs_block preBlk6 := symRun {} [preHead6] 0x16a0#64 1
shrincs_block headBlk6 := symRun {} headCode6 0x16a4#64 10
shrincs_block midBlk6 := symRun {} midCode6 0x1664#64 5

theorem base6_plain {c : Nat} (h : c < 13) : kgBase6 c = 0x160c#64 := by
  unfold kgBase6; rw [if_pos h]

theorem base6_abs {c : Nat} (h : 13 ≤ c) : kgBase6 c = 0x1608#64 := by
  unfold kgBase6; rw [if_neg (by omega)]

def EndOK6 (image : Image) (tab dst c : Nat) : Prop :=
  ∀ {y : MachineState} {x : Node}, y.pc = kgSite5 c + 4#64 → NodeRegs y .x28 .x29 .x30 x →
    y.getReg .x8 = kgBase6 c → y.getReg .x9 = BitVec.ofNat 64 (dst+24*(c-19)) →
    (c < 19 → y.getReg .x14 = BitVec.ofNat 64 (pairA (pairIndex (row91 3) c))) →
    y.getReg .x15 = kgEnd5 dst c → y.getReg .x22 = 0x3600#64 →
    y.getReg .x23 = BitVec.ofNat 64 tab →
    ∃ t, Steps image y (ext5 c) (ext5 c) t ∧ t.pc = kgStart5 (c+1) ∧
      RegsPreserved (.x8 :: .x9 :: .x14 :: .x15 :: walkRegs) y t ∧ Saved dst (row91 3) c y t x ∧
      t.getReg .x8 = kgBase6 (c+1) ∧
      t.getReg .x9 = BitVec.ofNat 64 (dst+24*(c+1-19)) ∧
      (c+1 < 19 → t.getReg .x14 = BitVec.ofNat 64 (pairA (pairIndex (row91 3) (c+1)))) ∧
      t.getReg .x15 = kgEnd5 dst (c+1) ∧
      (c = 12 → t.getReg .x17 + 340#64 = pointerBase tab 3 13 42) ∧
      (c ≠ 12 → t.getReg .x17 = y.getReg .x17)

theorem end_ok6 {src dst : Nat} (code : CodeAt image kgLeaf5 leafCode6) (space : Space src dst)
    (c : Nat) (hc : c < 22) : EndOK6 image tab dst c := by
  intro y x py nd y8 y9 y14 y15 y22 y23
  have p3 : (row91 3).plain = 13 := plain3
  have m3 : (row91 3).m = 7 := rfl
  by_cases c12 : c < 12
  · have i14 := y14 (by omega)
    have pidx : pairIndex (row91 3) c = c/2 := by unfold pairIndex; rw [if_pos (by omega)]
    rw [pidx] at i14
    have b8 : kgBase6 (c+1) = kgBase6 c := by
      rw [base6_plain (c := c+1) (by omega),base6_plain (c := c) (by omega)]
    have e15 : kgEnd5 dst (c+1) = kgEnd5 dst c := by
      rw [end5_plain (c := c+1) (by omega),end5_plain (c := c) (by omega)]
    by_cases ev : c % 2 = 0
    · -- even member of a plain pair
      have site : kgSite5 c + 4#64 = 0x1614#64 := by unfold kgSite5; rw [if_pos c12,if_pos ev]; rfl
      rw [site] at py
      obtain ⟨t,st,pt,rg,pw⟩ := even_run (base := 0x1614#64) (by omega)
        (sub_at6 code 4 4 (by decide)) py i14 nd
      have k : ext5 c = 4 := by unfold ext5; split_ifs; omega
      refine ⟨t,k ▸ st,?_,rg.mono (by decide),?_,?_,?_,?_,?_,?_,?_⟩
      · rw [pt]; unfold kgStart5 kgSite5
        split_ifs <;> first | omega | rfl
      · unfold Saved; rw [if_pos (by omega)]
        have : memberIndex (row91 3) c = 0 := by unfold memberIndex; rw [if_pos (by omega)]; omega
        rw [pidx,this]; exact pw
      · rw [rg _ (by decide),y8,b8]
      · rw [rg _ (by decide),y9]; exact congrArg (BitVec.ofNat 64) (by omega)
      · intro _
        rw [rg _ (by decide),i14]
        unfold pairIndex; rw [if_pos (by omega)]
        congr 2; omega
      · rw [rg _ (by decide),y15,e15]
      · intro e; omega
      · intro _; exact rg _ (by decide)
    · -- odd member of a plain pair, then the pair loop
      have site : kgSite5 c + 4#64 = 0x1628#64 := by unfold kgSite5; rw [if_pos c12,if_neg ev]; rfl
      rw [site] at py
      obtain ⟨t1,st1,pt1,rg1,t14,pw⟩ := odd_run (base := 0x1628#64) (by omega)
        (sub_at6 code 9 7 (by decide)) py i14 nd
      have mi : memberIndex (row91 3) c = 1 := by unfold memberIndex; rw [if_pos (by omega)]; omega
      have c15 : t1.getReg .x15 = 0x37b0#64 := by
        rw [rg1 _ (by decide),y15,end5_plain (by omega)]
      obtain ⟨t2,st2,pt2,rg2,mt2⟩ := pair_loop5 (sub_at6 code 16 1 (by decide)) (pt1.trans rfl)
        (by unfold pairA; omega) (by omega) t14 c15
      by_cases e11 : c = 11
      · -- the last plain pair: on to chain 12
        subst e11
        have pt2' : t2.pc = 0x1648#64 := by rw [pt2]; decide
        obtain ⟨t,st3,pt3,rg3,mt3⟩ := pick5_run (sub_at6 code 17 2 (by decide)) pt2'
        have x14' : t2.getReg .x14 = BitVec.ofNat 64 (pairA (11/2+1)) := by
          rw [rg2 _ (by decide),t14]
        refine ⟨t,(st1.trans st2).trans st3,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · rw [pt3,x14']; decide
        · exact (RegsPreserved.trans (c := .x8 :: .x9 :: .x14 :: .x15 :: walkRegs) rg1 rg2
            (by decide) (by decide)).trans rg3 (by decide) (by decide)
        · unfold Saved; rw [if_pos (by decide),pidx,mi]
          exact (pw.mem_eq mt2).mem_eq mt3
        · rw [rg3 _ (by decide),rg2 _ (by decide),rg1 _ (by decide),y8,b8]
        · rw [rg3 _ (by decide),rg2 _ (by decide),rg1 _ (by decide),y9]
        · intro _
          rw [rg3 _ (by decide),x14']; decide
        · rw [rg3 _ (by decide),rg2 _ (by decide),c15,end5_plain (c := 11+1) (by omega)]
        · intro h; exact absurd h (by decide)
        · intro _; rw [rg3 _ (by decide),rg2 _ (by decide),rg1 _ (by decide)]
      · have k : ext5 c = 7 + 1 := by unfold ext5; split_ifs; omega
        refine ⟨t2,k ▸ st1.trans st2,?_,rg1.trans rg2 (by decide) (by decide),?_,?_,?_,?_,?_,?_,?_⟩
        · rw [pt2,if_neg (by unfold pairA; omega)]
          unfold kgStart5 kgSite5
          split_ifs <;> first | omega | rfl
        · unfold Saved; rw [if_pos (by omega),pidx,mi]
          exact pw.mem_eq mt2
        · rw [rg2 _ (by decide),rg1 _ (by decide),y8,b8]
        · rw [rg2 _ (by decide),rg1 _ (by decide),y9]; exact congrArg (BitVec.ofNat 64) (by omega)
        · intro _
          rw [rg2 _ (by decide),t14]
          unfold pairIndex; rw [if_pos (by omega)]
          congr 2; omega
        · rw [rg2 _ (by decide),rg1 _ (by decide),y15,e15]
        · intro e; omega
        · intro _; rw [rg2 _ (by decide),rg1 _ (by decide)]
  by_cases e12 : c = 12
  · -- chain 12: even member, then the absorbing pairs through the same loop
    subst e12
    have i14 : y.getReg .x14 = BitVec.ofNat 64 (pairA 6) := y14 (by decide)
    have site : kgSite5 12 + 4#64 = 0x1654#64 := by decide
    rw [site] at py
    obtain ⟨t1,st1,pt1,rg1,pw⟩ := even_run (base := 0x1654#64) (by omega)
      (sub_at6 code 20 4 (by decide)) py i14 nd
    have st2 := symRun_sound midBlk6 (sub_at6 code 24 5 (by decide)) t1 (pt1.trans rfl) trivial
    refine ⟨_,st1.trans st2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simp only [Result.toState,SymState.toState_pc,midBlk6.res,E.eval]; decide
    · exact rg1.trans (SymState.regsPreserved (clob := [.x8,.x14,.x15,.x17]) rfl t1 _) (by decide)
        (by decide)
    · unfold Saved; rw [if_pos (by decide)]
      exact pw.mem_eq (SymState.memEq_of_nil rfl t1 _)
    · simp only [Result.toState,SymState.toState_getReg,midBlk6.res,RegFile.get,RegFile.set,E.eval,
        BinOp.eval]
      rw [rg1 _ (by decide),y8]; decide
    · simp only [Result.toState,SymState.toState_getReg,midBlk6.res,RegFile.get,RegFile.set,E.eval]
      rw [rg1 _ (by decide),y9]
    · intro _
      simp only [Result.toState,SymState.toState_getReg,midBlk6.res,RegFile.get,RegFile.set,E.eval,
        BinOp.eval]
      rw [rg1 _ (by decide),i14]
      decide
    · simp only [Result.toState,SymState.toState_getReg,midBlk6.res,RegFile.get,RegFile.set,E.eval,
        BinOp.eval]
      rw [rg1 _ (by decide),y22,end5_abs (c := 12+1) (by omega) (by omega)]
      decide
    · intro _
      simp only [Result.toState,SymState.toState_getReg,midBlk6.res,RegFile.get,RegFile.set,E.eval,
        BinOp.eval]
      rw [rg1 _ (by decide),y23,BitVec.add_assoc,
        show (18446744073709551444#64 + 340#64 : Word) = BitVec.ofNat 64 168 from rfl,bv_ofNat_add]
      rfl
    · intro h; exact absurd rfl h
  by_cases c19 : c < 19
  · -- absorbing pairs
    have i14 := y14 c19
    have pidx : pairIndex (row91 3) c = 7 + (c-13)/2 := by
      unfold pairIndex; rw [if_neg (by omega),p3,m3]
    rw [pidx] at i14
    have b8 : kgBase6 (c+1) = kgBase6 c := by
      rw [base6_abs (c := c+1) (by omega),base6_abs (c := c) (by omega)]
    by_cases od : c % 2 = 1
    · -- even member
      have e15 : kgEnd5 dst (c+1) = kgEnd5 dst c := by
        rw [end5_abs (c := c+1) (by omega) (by omega),end5_abs (c := c) (by omega) (by omega)]
      have site : kgSite5 c + 4#64 = 0x1614#64 := by
        unfold kgSite5; rw [if_neg c12,if_neg e12,if_pos c19,if_pos od]; rfl
      rw [site] at py
      obtain ⟨t,st,pt,rg,pw⟩ := even_run (base := 0x1614#64) (by omega)
        (sub_at6 code 4 4 (by decide)) py i14 nd
      have k : ext5 c = 4 := by unfold ext5; split_ifs; omega
      refine ⟨t,k ▸ st,?_,rg.mono (by decide),?_,?_,?_,?_,?_,?_,?_⟩
      · rw [pt]; unfold kgStart5 kgSite5
        split_ifs <;> first | omega | rfl
      · unfold Saved; rw [if_pos (by omega)]
        have : memberIndex (row91 3) c = 0 := by unfold memberIndex; rw [if_neg (by omega),p3]; omega
        rw [pidx,this]; exact pw
      · rw [rg _ (by decide),y8,b8]
      · rw [rg _ (by decide),y9]; exact congrArg (BitVec.ofNat 64) (by omega)
      · intro _
        rw [rg _ (by decide),i14]
        unfold pairIndex; rw [if_neg (by omega),p3,m3]
        congr 2; omega
      · rw [rg _ (by decide),y15,e15]
      · intro e; omega
      · intro _; exact rg _ (by decide)
    · -- odd member, then the pair loop
      have site : kgSite5 c + 4#64 = 0x1628#64 := by
        unfold kgSite5; rw [if_neg c12,if_neg e12,if_pos c19,if_neg od]; rfl
      rw [site] at py
      obtain ⟨t1,st1,pt1,rg1,t14,pw⟩ := odd_run (base := 0x1628#64) (by omega)
        (sub_at6 code 9 7 (by decide)) py i14 nd
      have mi : memberIndex (row91 3) c = 1 := by unfold memberIndex; rw [if_neg (by omega),p3]; omega
      have c15 : t1.getReg .x15 = 0x38d0#64 := by
        rw [rg1 _ (by decide),y15,end5_abs (by omega) c19]
      obtain ⟨t2,st2,pt2,rg2,mt2⟩ := pair_loop5 (sub_at6 code 16 1 (by decide)) (pt1.trans rfl)
        (by unfold pairA; omega) (by omega) t14 c15
      by_cases e18 : c = 18
      · -- the last absorbing pair: on to the roots
        subst e18
        have pt2' : t2.pc = 0x1648#64 := by rw [pt2]; decide
        obtain ⟨t3,st3,pt3,rg3,mt3⟩ := pick5_run (sub_at6 code 17 2 (by decide)) pt2'
        have x14' : t2.getReg .x14 = BitVec.ofNat 64 (pairA (7 + (18-13)/2 + 1)) := by
          rw [rg2 _ (by decide),t14]
        have pt3' : t3.pc = 0x1678#64 := by rw [pt3,x14']; decide
        have st4 := symRun_sound rootEndBlk5 (sub_at6 code 29 1 (by decide)) t3 pt3' trivial
        refine ⟨_,((st1.trans st2).trans st3).trans st4,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · simp only [Result.toState,SymState.toState_pc,rootEndBlk5.res,E.eval]; decide
        · exact ((RegsPreserved.trans (c := .x8 :: .x9 :: .x14 :: .x15 :: walkRegs) rg1 rg2
            (by decide) (by decide)).trans (c := .x8 :: .x9 :: .x14 :: .x15 :: walkRegs) rg3
            (by decide) (by decide)).trans
            (SymState.regsPreserved (clob := [.x15]) rfl t3 _) (by decide) (by decide)
        · unfold Saved; rw [if_pos (by decide),pidx,mi]
          exact ((pw.mem_eq mt2).mem_eq mt3).mem_eq (SymState.memEq_of_nil rfl t3 _)
        · simp only [Result.toState,SymState.toState_getReg,rootEndBlk5.res,RegFile.get,RegFile.set,
            E.eval]
          rw [rg3 _ (by decide),rg2 _ (by decide),rg1 _ (by decide),y8,b8]
        · simp only [Result.toState,SymState.toState_getReg,rootEndBlk5.res,RegFile.get,RegFile.set,
            E.eval]
          rw [rg3 _ (by decide),rg2 _ (by decide),rg1 _ (by decide),y9]
        · intro h; exact absurd h (by decide)
        · simp only [Result.toState,SymState.toState_getReg,rootEndBlk5.res,RegFile.get,RegFile.set,
            E.eval,BinOp.eval]
          rw [rg3 _ (by decide),rg2 _ (by decide),rg1 _ (by decide),y9,
            end5_root (c := 18+1) (by omega),show (72#64 : Word) = BitVec.ofNat 64 72 from rfl,
            bv_ofNat_add]
        · intro h; exact absurd h (by decide)
        · intro _
          simp only [Result.toState,SymState.toState_getReg,rootEndBlk5.res,RegFile.get,RegFile.set,
            E.eval]
          rw [rg3 _ (by decide),rg2 _ (by decide),rg1 _ (by decide)]
      · have e15 : kgEnd5 dst (c+1) = kgEnd5 dst c := by
          rw [end5_abs (c := c+1) (by omega) (by omega),end5_abs (c := c) (by omega) (by omega)]
        have k : ext5 c = 7 + 1 := by unfold ext5; split_ifs; omega
        refine ⟨t2,k ▸ st1.trans st2,?_,rg1.trans rg2 (by decide) (by decide),?_,?_,?_,?_,?_,?_,?_⟩
        · rw [pt2,if_neg (by unfold pairA; omega)]
          unfold kgStart5 kgSite5
          split_ifs <;> first | omega | rfl
        · unfold Saved; rw [if_pos (by omega),pidx,mi]
          exact pw.mem_eq mt2
        · rw [rg2 _ (by decide),rg1 _ (by decide),y8,b8]
        · rw [rg2 _ (by decide),rg1 _ (by decide),y9]; exact congrArg (BitVec.ofNat 64) (by omega)
        · intro _
          rw [rg2 _ (by decide),t14]
          unfold pairIndex; rw [if_neg (by omega),p3,m3]
          congr 2; omega
        · rw [rg2 _ (by decide),rg1 _ (by decide),y15,e15]
        · intro e; omega
        · intro _; rw [rg2 _ (by decide),rg1 _ (by decide)]
  · -- roots
    have site : kgSite5 c + 4#64 = 0x1680#64 := by
      unfold kgSite5; rw [if_neg c12,if_neg e12,if_neg c19]; rfl
    rw [site] at py
    obtain ⟨t1,st1,pt1,rg1,t9,rw1⟩ := root_run (base := 0x1680#64) (i := c-19) space (by omega)
      (sub_at6 code 31 4 (by decide)) py y9 nd
    have c15 : t1.getReg .x15 = BitVec.ofNat 64 (dst+72) := by
      rw [rg1 _ (by decide),y15,end5_root (by omega)]
    have := space.dstHi
    obtain ⟨t,st2,pt,rg2,mt⟩ := root_loop5 (sub_at6 code 35 1 (by decide)) (pt1.trans rfl)
      (by omega) (by omega) t9 c15
    have k : ext5 c = 4 + 1 := by unfold ext5; split_ifs; omega
    refine ⟨t,k ▸ st1.trans st2,?_,rg1.trans rg2 (by decide) (by decide),?_,?_,?_,?_,?_,?_,?_⟩
    · rw [pt]
      by_cases e : c = 21
      · subst e; rw [if_pos (by omega)]; rfl
      · rw [if_neg (by omega)]
        unfold kgStart5 kgSite5
        split_ifs <;> first | omega | rfl
    · unfold Saved; rw [if_neg (by omega),p3]
      exact rw1.mem_eq mt
    · rw [rg2 _ (by decide),rg1 _ (by decide),y8,base6_abs (c := c) (by omega),
        base6_abs (c := c+1) (by omega)]
    · rw [rg2 _ (by decide),t9]; exact congrArg (BitVec.ofNat 64) (by omega)
    · intro h; omega
    · rw [rg2 _ (by decide),c15,end5_root (c := c+1) (by omega)]
    · intro e; omega
    · intro _; rw [rg2 _ (by decide),rg1 _ (by decide)]

/-! ### Chains, the loop and the whole body -/

end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine
