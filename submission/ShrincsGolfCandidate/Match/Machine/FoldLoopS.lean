-- Modified 2026-12-19 (Yukon, S-La: the signer's leaf chain calls rolled into one loop; ours)
import ShrincsGolfCandidate.Match.Machine.FoldCalls

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Scheme.Fold
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 16384
set_option linter.unusedSimpArgs false
namespace Survive.Fold91
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
namespace Trace.Compact
open SFit (activeBase activeCount bitmap cacheEnd points)
set_option maxHeartbeats 2000000
variable {image : Image} {base : Word} {l : Fin 4} {c tree lf src dst i j n : Nat}
    {s t u : MachineState} {x : S54F.Sends} {v : S54F.Table} {tr : Bool} {tab : Nat}

def blk (i n : Nat) := (loopWords.drop i).take n

shrincs_block bEnt := symRun {} (blk 0 1) 0x2a20#64 1
shrincs_block bHead := symRun {} (blk 1 10) 0x2a24#64 10
shrincs_block bOdd := symRun {} (blk 11 4) 0x2a4c#64 4
shrincs_block bShort := symRun {} (blk 15 3) 0x2a5c#64 3
shrincs_block bLong := symRun {} (blk 16 2) 0x2a60#64 2
shrincs_block bEven := symRun {} (blk 18 11) 0x2a68#64 11
shrincs_block bKind := symRun {} (blk 23 6) 0x2a7c#64 6
shrincs_block bCallP := symRun {} (blk 29 1) 0x2a94#64 1
shrincs_block bBack := symRun {} (blk 30 1) 0x2a98#64 1
shrincs_block bCallA := symRun {} (blk 31 1) 0x2a9c#64 1
shrincs_block bRec := symRun {} (blk 32 7) 0x2aa0#64 7
shrincs_block bSlot := symRun {} (blk 39 9) 0x2abc#64 9
shrincs_block bH0 := symRun {} (blk 48 5) 0x2ae0#64 5
shrincs_block bNext := symRun {} (blk 59 2) 0x2b0c#64 2
shrincs_block bH1 := symRun {} (blk 53 8) 0x2af4#64 8
shrincs_block bRoot := symRun {} (blk 61 10) 0x2b14#64 10



def retPC (p : Bool) : Word := if p then 0x2a98#64 else 0x2aa0#64

def HeadOK (l : Fin 4) (c : Nat) (tr : Bool) : Prop :=
  (anchor l tr &&& 4#64 == 0#64) = decide (l.val % 2 = 0) ∧
  (l.val % 2 = 0 →
    53#64 - (if BitVec.ult (W c) 1#64 then 1#64 else 0#64) = W ((row91 l).top c) ∧
    BitVec.slt 0#64 ((W c + 18446744073709551605#64) * 216#64) = !plainAt l c ∧
    (plainAt l c = false → (W c + 18446744073709551605#64) * 216#64 + 18446744073709551612#64 =
      W (tabOffset l (c-(row91 l).plain) ((row91 l).top c)))) ∧
  (l.val % 2 = 1 →
    ((if BitVec.ult (W c) 2#64 then 1#64 else 0#64) == 0#64) = decide (2 ≤ c) ∧
    (2 ≤ c → 42#64 = W ((row91 l).top c)) ∧ (c < 2 → anchor l tr >>> 8 = W ((row91 l).top c)) ∧
    BitVec.slt 0#64 ((W c + 18446744073709551604#64) * 172#64) = !plainAt l c ∧
    (plainAt l c = false → (W c + 18446744073709551604#64) * 172#64 + 18446744073709551612#64 =
      W (tabOffset l (c-(row91 l).plain) ((row91 l).top c)))) ∧
  ((anchor l tr + 4#64) &&& 18446744073709551614#64) = north (anchor l tr) true ∧
  ((anchor l tr + 8#64) &&& 18446744073709551614#64) = north (anchor l tr) false ∧
  JumpOK (north (anchor l tr) (plainAt l c)) (walkPC l (if plainAt l c then 0 else 13) tr) ∧
  walkPC l (if plainAt l c then 0 else 13) tr = walkPC l c tr

instance (l : Fin 4) (c : Nat) (tr : Bool) : Decidable (HeadOK l c tr) := by
  unfold HeadOK; infer_instance

theorem head_ok (l : Fin 4) (c : Nat) (tr : Bool) (md : GoodMode l tr) (hc : c < (row91 l).size) :
    HeadOK l c tr := by
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  have all : ∀ (a : Fin 4) (b : Fin 22) (m : Bool), GoodMode a m → b.val < (row91 a).size →
      HeadOK a b.val m := by decide +kernel
  exact all l ⟨c,cl⟩ tr md hc

def TailOK (l : Fin 4) (c : Nat) (tr : Bool) : Prop :=
  (anchor l tr &&& 4#64) >>> 2 = W (l.val % 2) ∧
  (!BitVec.slt (W c - W (l.val % 2)) 18#64) = decide ((row91 l).plain+6 ≤ c) ∧
  (c < (row91 l).plain+6 →
    (W c + ((((if BitVec.ult (W c) 13#64 then 1#64 else 0#64) ^^^ 1#64) &&& W (l.val % 2)))) * 36#64 =
      W (72*pairIndex (row91 l) c + 36*memberIndex (row91 l) c) ∧
    (W c + ((((if BitVec.ult (W c) 13#64 then 1#64 else 0#64) ^^^ 1#64) &&& W (l.val % 2)))) &&& 1#64 =
      W (memberIndex (row91 l) c)) ∧
  ((row91 l).plain+6 ≤ c →
    ((W c - W (l.val % 2)) <<< 3) + ((W c - W (l.val % 2)) <<< 4) + 18446744073709551184#64 =
      W (24*(c-((row91 l).plain+6))) ∧
    ((W c - W (l.val % 2)) <<< 3) + ((W c - W (l.val % 2)) <<< 4) + 18446744073709551192#64 =
      W (24*(c-((row91 l).plain+6))+8) ∧
    ((W c - W (l.val % 2)) <<< 3) + ((W c - W (l.val % 2)) <<< 4) + 18446744073709551200#64 =
      W (24*(c-((row91 l).plain+6))+16) ∧
    (W c - W (l.val % 2) != 20#64) = decide (c+1 < (row91 l).size))

instance (l : Fin 4) (c : Nat) (tr : Bool) : Decidable (TailOK l c tr) := by
  unfold TailOK; infer_instance

theorem tail_ok (l : Fin 4) (c : Nat) (tr : Bool) (md : GoodMode l tr) (hc : c < (row91 l).size) :
    TailOK l c tr := by
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  have all : ∀ (a : Fin 4) (b : Fin 22) (m : Bool), GoodMode a m → b.val < (row91 a).size →
      TailOK a b.val m := by decide +kernel
  exact all l ⟨c,cl⟩ tr md hc



theorem blk_at (h : CodeAt image 0x2a20 loopWords) (i n : Nat) {pc : Word}
    (e : 0x2a20#64 + BitVec.ofNat 64 (4*i) = pc ∧ i + n ≤ loopWords.length) :
    CodeAt image pc (blk i n) := by
  obtain ⟨e1,e2⟩ := e
  have := CodeAt.sub h i n e2
  subst e1; exact this

theorem res_pc (r : Result) (s : MachineState) : (r.toState s).pc = r.pc.eval s := rfl

theorem link_regs {s u t : MachineState} {a : Word} (ru : RegsPreserved walkRegs s u)
    (rt : RegsPreserved [.x4] u t) (h4 : t.getReg .x4 = a) :
    RegsPreserved walkRegs (s.setReg .x4 a) t := by
  intro r hr
  by_cases e : r = .x4
  · subst e; rw [h4,MachineState.getReg_setReg_eq (by decide)]
  · rw [rt r (by simpa using e),ru r hr,MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm e)]

structure PreCall (tab : Nat) (l : Fin 4) (lf c : Nat) (tr : Bool) (z : Node) (s : MachineState) : Prop where
  pc : s.pc = if plainAt l c then 0x2a94#64 else 0x2a9c#64
  x8 : s.getReg .x8 = anchor l tr
  node : NodeRegs s .x28 .x29 .x30 z
  x10 : s.getReg .x10 = 0x1000#64
  x13 : s.getReg .x13 = packHdr0 0 KIND_F_HT l lf c 0 0
  x16 : s.getReg .x16 = W ((row91 l).top c)
  x17 : plainAt l c = false → s.getReg .x17 = pointerBase tab l c ((row91 l).top c)

theorem call_run (md : GoodMode l tr) (hc : c < (row91 l).size) (links : Sites image)
    (code : CodeAt image 0x2a20 loopWords) {z : Node} (h : PreCall tab l lf c tr z s) :
    ∃ t, Steps image s 2 2 t ∧ t.pc = walkPC l c tr ∧ t.getReg .x4 = retPC (plainAt l c) ∧
      RegsPreserved [.x4] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  obtain ⟨_,_,_,hn,ha,hj,hw⟩ := head_ok l c tr md hc
  have s0 := links.entry l tr md
  have pc := h.pc
  revert hj hw pc
  cases hp : plainAt l c <;> intro hj hw pc <;> simp only [Bool.false_eq_true,if_false,if_true] at pc hj hw
  · have st := symRun_sound bCallA (blk_at code 31 1 (by decide)) s pc trivial
    generalize e : bCallA.res.toState s = u at st
    have pu : u.pc = north (anchor l tr) false := by
      rewrite [← e]; rw [← ha,← h.x8]; rfl
    have link : jumpAt image (north (anchor l tr) false) (walkPC l 13 tr) :=
      CodeAt.sub s0 2 1 (by simp [headerBlock])
    have j := jump_run hj link pu
    rw [hw] at j
    refine ⟨_,st.trans j,rfl,?_,?_,?_⟩
    · rw [MachineState.getReg_setPC]; rewrite [← e]; rfl
    · intro r hr
      rw [MachineState.getReg_setPC]; rewrite [← e]
      exact SymState.regsPreserved (clob := [.x4]) rfl s _ r hr
    · intro a; rewrite [← e]; rfl
  · have st := symRun_sound bCallP (blk_at code 29 1 (by decide)) s pc trivial
    generalize e : bCallP.res.toState s = u at st
    have pu : u.pc = north (anchor l tr) true := by
      rewrite [← e]; rw [← hn,← h.x8]; rfl
    have link : jumpAt image (north (anchor l tr) true) (walkPC l 0 tr) :=
      CodeAt.sub s0 1 1 (by simp [headerBlock])
    have j := jump_run hj link pu
    rw [hw] at j
    refine ⟨_,st.trans j,rfl,?_,?_,?_⟩
    · rw [MachineState.getReg_setPC]; rewrite [← e]; rfl
    · intro r hr
      rw [MachineState.getReg_setPC]; rewrite [← e]
      exact SymState.regsPreserved (clob := [.x4]) rfl s _ r hr
    · intro a; rewrite [← e]; rfl

theorem hdr_word (hlo : lf < 1024) (hc : c < 22) {tree src dst : Nat} {x : S54F.Sends} {v : S54F.Table}
    (g : GenAtBase tab l tree lf src dst x c v s) :
    (W c <<< 28) ||| s.getReg .x24 = packHdr0 0 KIND_F_HT l lf c 0 0 := by
  have hdr := packHdr0_fHt l lf c (by omega) (by omega) (by omega)
  rw [BitVec.or_comm] at hdr
  rw [g.x24]; exact hdr

theorem ptr_word {m k : Word} {off : Nat} (h : m + k = W off) :
    (m + W tab) + k = W (tab + off) := by
  rw [BitVec.add_assoc,BitVec.add_comm (W tab),← BitVec.add_assoc,h,BitVec.add_comm,W,W,W,bv_ofNat_add]

theorem pre_run (sp : Space src dst) (hlo : lf < 1024) (hc : c < (row91 l).size) (md : GoodMode l tr)
    (code : CodeAt image 0x2a20 loopWords)
    (pc : s.pc = 0x2a24#64) (x13 : s.getReg .x13 = W c) (mode : s.getReg .x8 = anchor l tr)
    (g : GenAtBase tab l tree lf src dst x c v s) :
    ∃ u, Steps image s (headS l c - 2) (headS l c + 1) u ∧ PreCall tab l lf c tr (x c) u ∧
      RegsPreserved walkRegs s u ∧ ∀ a, u.getMem a = s.getMem a := by
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  obtain ⟨hpar,hev,hod,_⟩ := head_ok l c tr md hc
  have ad : s.getReg .x21 + ((s.getReg .x13 <<< 3) + (s.getReg .x13 <<< 4)) = W (src+24*c) := by
    rw [g.x21,x13,index_sum c cl]; exact bv_ofNat_add _ _
  have h8 := sp.src8
  have lim := sp.srcHi
  have s1 := symRun_sound bHead (blk_at code 1 10 (by decide)) s pc (by
    change accessValid (s.getReg .x21 + ((s.getReg .x13 <<< 3) + (s.getReg .x13 <<< 4)) + 16#64) 8 = true ∧
      accessValid (s.getReg .x21 + ((s.getReg .x13 <<< 3) + (s.getReg .x13 <<< 4)) + 8#64) 8 = true ∧
      accessValid (s.getReg .x21 + ((s.getReg .x13 <<< 3) + (s.getReg .x13 <<< 4)) + 0#64) 8 = true
    rw [ad]
    have v (k : Nat) (h : k ≤ 16) (e : k%8 = 0) :
        accessValid (W (src+24*c) + W k) 8 = true := by
      rw [W,W,bv_ofNat_add]; exact ofNat_valid (by omega) (by omega)
    exact ⟨v 16 le_rfl rfl,v 8 (by decide) rfl,v 0 (by decide) rfl⟩)
  generalize e1 : bHead.res.toState s = t1 at s1
  have p1 : t1.pc = if (s.getReg .x8 &&& 4#64 == 0#64) = true then 0x2a68#64 else 0x2a4c#64 := by
    rewrite [← e1]; rfl
  rw [mode,hpar] at p1
  have r1 : RegsPreserved [.x6,.x7,.x10,.x16,.x28,.x29,.x30] s t1 := by
    rewrite [← e1]; exact SymState.regsPreserved rfl s _
  have m1 : ∀ a, t1.getMem a = s.getMem a := by rewrite [← e1]; exact SymState.memEq_of_nil rfl s _
  have n1 : NodeRegs t1 .x28 .x29 .x30 (x c) := by
    have inp : NodeAt s (W (src+24*c)) (x c) := g.inputs c hc
    rw [← ad] at inp
    rewrite [← e1]; exact inp
  have q1 : t1.getReg .x10 = 0x1000#64 := by rewrite [← e1]; exact g.x26
  have k1 : t1.getReg .x13 = W c := (r1 _ (by decide)).trans x13
  have a1 : t1.getReg .x8 = anchor l tr := (r1 _ (by decide)).trans mode
  have y1 : t1.getReg .x24 = s.getReg .x24 := r1 _ (by decide)
  have w1 : t1.getReg .x23 = W tab := (r1 _ (by decide)).trans g.x23
  by_cases ev : l.val % 2 = 0
  ·
    obtain ⟨cnt,knd,ptr⟩ := hev ev
    rw [if_pos (by simpa using ev)] at p1
    have s2 := symRun_sound bEven (blk_at code 18 11 (by decide)) t1 p1 trivial
    generalize e2 : bEven.res.toState t1 = t2 at s2
    have r2 : RegsPreserved [.x6,.x13,.x16,.x17] t1 t2 := by
      rewrite [← e2]; exact SymState.regsPreserved rfl t1 _
    have hs : headS l c - 2 = 10 + 11 := by unfold headS; rw [if_pos ev]
    have hk : headS l c + 1 = 10 + 14 := by unfold headS; rw [if_pos ev]
    refine ⟨t2,(s1.trans s2).of_eq hs.symm hk.symm,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
    · have q : t2.pc = E.eval t1 bEven.res.pc := by rewrite [← e2]; exact res_pc _ _
      rw [show bEven.res.pc = E.ite .lt (.c 0#64) (.bin .mul (.bin .add (.reg .x13)
        (.c 18446744073709551605#64)) (.c 216#64)) (.c 10908#64) (.c 10900#64) from rfl] at q
      simp only [E.eval,CmpOp.eval,BinOp.eval,k1] at q
      rw [q,knd]; cases plainAt l c <;> rfl
    · exact (r2 _ (by decide)).trans a1
    · exact nrKeep n1 r2 (by decide)
    · exact (r2 _ (by decide)).trans q1
    · rewrite [← e2]
      change (t1.getReg .x13 <<< 28) ||| t1.getReg .x24 = _
      rw [k1,y1]; exact hdr_word hlo cl g
    · rewrite [← e2]
      change 53#64 - (if BitVec.ult (t1.getReg .x13) 1#64 then 1#64 else 0#64) = _
      rw [k1]; exact cnt
    · intro hp
      rewrite [← e2]
      change ((t1.getReg .x13 + 18446744073709551605#64) * 216#64 + t1.getReg .x23) +
        18446744073709551612#64 = _
      rw [k1,w1]; exact ptr_word (ptr hp)
    · exact r1.trans r2 (by decide) (by decide)
    · intro a; rewrite [← e2]; exact (SymState.memEq_of_nil rfl t1 _ a).trans (m1 a)
  ·
    have od : l.val % 2 = 1 := by omega
    obtain ⟨sh,cl2,cs2,knd,ptr⟩ := hod od
    rw [if_neg (by simpa using ev)] at p1
    have s2 := symRun_sound bOdd (blk_at code 11 4 (by decide)) t1 p1 trivial
    generalize e2 : bOdd.res.toState t1 = t2 at s2
    have r2 : RegsPreserved [.x6,.x16,.x17] t1 t2 := by
      rewrite [← e2]; exact SymState.regsPreserved rfl t1 _
    have p2 : t2.pc = if 2 ≤ c then 0x2a60#64 else 0x2a5c#64 := by
      rewrite [← e2]
      change (if ((if BitVec.ult (t1.getReg .x13) 2#64 then 1#64 else 0#64) == 0#64) = true
        then 0x2a60#64 else 0x2a5c#64) = _
      rw [k1,sh]; by_cases h2 : 2 ≤ c <;> simp [h2]
    have m2 : ∀ a, t2.getMem a = t1.getMem a := by rewrite [← e2]; exact SymState.memEq_of_nil rfl t1 _
    have x17 : t2.getReg .x17 = W c + 18446744073709551604#64 := by
      rewrite [← e2]; change t1.getReg .x13 + 18446744073709551604#64 = _; rw [k1]
    have mid : ∃ t3, Steps image t2 (if c < 2 then 3 else 2) (if c < 2 then 3 else 2) t3 ∧
        t3.pc = 0x2a7c#64 ∧ t3.getReg .x6 = 172#64 ∧ t3.getReg .x16 = W ((row91 l).top c) ∧
        RegsPreserved [.x6,.x16] t2 t3 ∧ ∀ a, t3.getMem a = t2.getMem a := by
      by_cases h2 : 2 ≤ c
      · rw [if_pos h2] at p2; rw [if_neg (show ¬ c < 2 by omega)]
        have s3 := symRun_sound bLong (blk_at code 16 2 (by decide)) t2 p2 trivial
        refine ⟨_,s3,rfl,rfl,?_,SymState.regsPreserved rfl t2 _,SymState.memEq_of_nil rfl t2 _⟩
        change t2.getReg .x16 = _
        rewrite [← e2]; exact cl2 h2
      · rw [if_neg h2] at p2; rw [if_pos (show c < 2 by omega)]
        have s3 := symRun_sound bShort (blk_at code 15 3 (by decide)) t2 p2 trivial
        refine ⟨_,s3,rfl,rfl,?_,SymState.regsPreserved rfl t2 _,SymState.memEq_of_nil rfl t2 _⟩
        change t2.getReg .x8 >>> 8 = _
        rw [(r2 _ (by decide)).trans a1]; exact cs2 (by omega)
    obtain ⟨t3,s3,p3,x6',x16',r3,m3⟩ := mid
    have s4 := symRun_sound bKind (blk_at code 23 6 (by decide)) t3 p3 trivial
    generalize e4 : bKind.res.toState t3 = t4 at s4
    have r4 : RegsPreserved [.x6,.x13,.x17] t3 t4 := by
      rewrite [← e4]; exact SymState.regsPreserved rfl t3 _
    have r23 : RegsPreserved [.x6,.x16,.x17] t1 t3 := r2.trans r3 (by decide) (by decide)
    have x17' : t3.getReg .x17 = W c + 18446744073709551604#64 := (r3 _ (by decide)).trans x17
    have hs : headS l c - 2 = 10 + (4 + (if c < 2 then 3 else 2) + 6) := by
      unfold headS; rw [if_neg ev]; split_ifs <;> omega
    have hk : headS l c + 1 = 10 + (4 + (if c < 2 then 3 else 2) + 9) := by
      unfold headS; rw [if_neg ev]; split_ifs <;> omega
    refine ⟨t4,(s1.trans ((s2.trans s3).trans s4)).of_eq hs.symm hk.symm,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
    · rewrite [← e4]
      change (if BitVec.slt 0#64 (t3.getReg .x17 * t3.getReg .x6) = true then 0x2a9c#64 else 0x2a94#64) = _
      rw [x17',x6',knd]; cases plainAt l c <;> rfl
    · exact (r4 _ (by decide)).trans ((r23 _ (by decide)).trans a1)
    · exact nrKeep n1 (RegsPreserved.trans (c := [.x6,.x13,.x16,.x17]) r23 r4 (by decide) (by decide)) (by decide)
    · exact (r4 _ (by decide)).trans ((r23 _ (by decide)).trans q1)
    · rewrite [← e4]
      change (t3.getReg .x13 <<< 28) ||| t3.getReg .x24 = _
      rw [(r23 _ (by decide)).trans k1,(r23 _ (by decide)).trans y1]; exact hdr_word hlo cl g
    · exact (r4 _ (by decide)).trans x16'
    · intro hp
      rewrite [← e4]
      change (t3.getReg .x17 * t3.getReg .x6 + t3.getReg .x23) + 18446744073709551612#64 = _
      rw [x17',x6',(r23 _ (by decide)).trans w1]; exact ptr_word (ptr hp)
    · exact r1.trans (RegsPreserved.trans (c := [.x6,.x13,.x16,.x17]) r23 r4 (by decide) (by decide)) (by decide) (by decide)
    · intro a
      rewrite [← e4]
      exact (SymState.memEq_of_nil rfl t3 _ a).trans ((m3 a).trans ((m2 a).trans (m1 a)))

theorem head_run (sp : Space src dst) (hlo : lf < 1024) (hc : c < (row91 l).size) (md : GoodMode l tr)
    (links : Sites image) (code : CodeAt image 0x2a20 loopWords)
    (pc : s.pc = 0x2a24#64) (x13 : s.getReg .x13 = W c) (mode : s.getReg .x8 = anchor l tr)
    (g : GenAtBase tab l tree lf src dst x c v s) :
    ∃ t, Steps image s (headS l c) (headS l c + 3) t ∧
      WalkAtBase tab (walkPC l c tr) l lf c 0 ((row91 l).top c) (x c) t ∧
      RegsPreserved walkRegs (s.setReg .x4 (retPC (plainAt l c))) t ∧ ∀ a, t.getMem a = s.getMem a := by
  have nz : (row91 l).top c ≠ 0 := by
    have := (row91 l).shape.2.2.1
    unfold S54F.Row.top S54F.Row.width; split <;> omega
  obtain ⟨u,su,hu,ru,mu⟩ := pre_run sp hlo hc md code pc x13 mode g
  obtain ⟨t,st,pt,t4,rt,mt⟩ := call_run md hc links code hu
  have reg : RegsPreserved (.x4 :: walkRegs) s t := ru.trans rt (by decide) (by decide)
  have h2 : 2 ≤ headS l c := by unfold headS; omega
  refine ⟨t,(su.trans st).of_eq (by omega) (by omega),⟨?_,nrKeep hu.node rt (by decide),
    (reg _ (by decide)).trans g.x5,(reg _ (by decide)).trans g.x11,(reg _ (by decide)).trans g.x12,
    (rt _ (by decide)).trans hu.x13,(rt _ (by decide)).trans hu.x16,
    (reg _ (by decide)).trans g.x25,(reg _ (by decide)).trans g.x27,?_⟩,link_regs ru rt t4,
    fun a => (mt a).trans (mu a)⟩
  · rw [loopPC,if_neg nz]; exact pt
  · split
    next h => exact (rt _ (by decide)).trans hu.x10
    next h => exact (rt _ (by decide)).trans (hu.x17 (decide_eq_false h))



theorem hdr_c (K l lf c st : Nat) (hc : c < 32) :
    ((packHdr0 0 K l lf c st 0 >>> 28) &&& 31#64 : Word) = W c := by
  apply BitVec.eq_of_toNat_eq
  have e : (31#64 : Word).toNat = 2 ^ 5 - 1 := rfl
  have t : (packHdr0 0 K l lf c st 0).toNat = (K % 16) * 2 ^ 8 + (l % 16) * 2 ^ 12 +
      (lf % 4096) * 2 ^ 16 + (c % 32) * 2 ^ 28 + (st % 128) * 2 ^ 33 := by
    unfold packHdr0; rw [bv_ofNat_toNat_of_lt (by omega)]; omega
  rw [BitVec.toNat_and,e,Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_ushiftRight,t,
    Nat.shiftRight_eq_div_pow,W,bv_ofNat_toNat_of_lt (by omega)]; omega

theorem swap_add (A D K : Word) : (A + D) + K = D + (A + K) := by
  rw [BitVec.add_assoc,BitVec.add_comm D K,← BitVec.add_assoc,BitVec.add_comm]

theorem back36 (a : Nat) (h : a + 36 < 2^64) : W (a+36) + 18446744073709551580#64 = W a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,W,W,bv_ofNat_toNat_of_lt h,bv_ofNat_toNat_of_lt (n := a) (by omega)]
  change (a + 36 + 18446744073709551580) % 2^64 = a
  omega

theorem h0_run {z : Node} {i : Nat} (hi : i < 10) (code : CodeAt image 0x2ae0#64 (blk 48 5))
    (pc : u.pc = 0x2ae0#64) (x6 : u.getReg .x6 = W (pairA i)) (nd : NodeRegs u .x28 .x29 .x30 z) :
    ∃ t, Steps image u 5 5 t ∧ t.pc = 0x2b0c#64 ∧ RegsPreserved [.x30] u t ∧
      PairWrite u t i 0 z := by
  replace x6 : u.getReg .x6 = BitVec.ofNat 64 (pairA i) := x6
  have a40 : BitVec.ofNat 64 (pairA i) + 40#64 = BitVec.ofNat 64 (pairA i+40) := bv_ofNat_add _ _
  have a48 : BitVec.ofNat 64 (pairA i) + 48#64 = BitVec.ofNat 64 (pairA i+48) := bv_ofNat_add _ _
  have run := symRun_sound bH0 code u pc (by
    simp only [Result.obligs,bH0.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x6,a40,a48,
      BitVec.add_zero]
    unfold pairA
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  refine ⟨_,run,rfl,SymState.regsPreserved rfl u _,?_,?_,?_⟩
  · intro a ha hb hd
    rw [Result.toState,SymState.toState_getMem]
    apply memEval_eq_of_ne
    simp only [bH0.res,List.forall_mem_cons,Addr.eval,E.eval,x6,a40,a48,BitVec.add_zero,
      List.not_mem_nil,false_implies,implies_true,and_true]
    unfold pairA at *
    repeat' constructor
    all_goals intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  · rw [lowAt,show pairA i+40+16*0+8=pairA i+48 by omega,show pairA i+40+16*0=pairA i+40 by omega]
    simp only [Result.toState,SymState.toState_getMem,bH0.res,memEval,Addr.eval,E.eval,x6,a40,a48,
      BitVec.add_zero,nodeLo0,nd.1,nd.2.1,if_true]
    unfold pairA
    repeat' rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
    exact ⟨rfl,rfl⟩
  · simp only [Result.toState,SymState.toState_getMem,bH0.res,memEval,Addr.eval,E.eval,x6,a40,a48,
      BitVec.add_zero,if_true,BinOp.eval,nd.2.2,↓reduceIte]
    rfl

theorem h1_run {z : Node} {i : Nat} (hi : i < 10) (code : CodeAt image 0x2af4#64 (blk 53 8))
    (pc : u.pc = 0x2af4#64) (x6 : u.getReg .x6 = W (pairA i+36)) (nd : NodeRegs u .x28 .x29 .x30 z) :
    ∃ t, Steps image u 8 8 t ∧ t.pc = 0x2a24#64 ∧ RegsPreserved [.x7,.x13,.x30] u t ∧
      t.getReg .x13 = u.getReg .x13 + 1#64 ∧ PairWrite u t i 1 z := by
  replace x6 : u.getReg .x6 = BitVec.ofNat 64 (pairA i+36) := x6
  have a20 : BitVec.ofNat 64 (pairA i+36) + 20#64 = BitVec.ofNat 64 (pairA i+56) := by
    rw [show (20#64 : Word) = BitVec.ofNat 64 20 from rfl,bv_ofNat_add]
  have a28 : BitVec.ofNat 64 (pairA i+36) + 28#64 = BitVec.ofNat 64 (pairA i+64) := by
    rw [show (28#64 : Word) = BitVec.ofNat 64 28 from rfl,bv_ofNat_add]
  have am : BitVec.ofNat 64 (pairA i+36) + 18446744073709551580#64 = BitVec.ofNat 64 (pairA i) :=
    back36 _ (by unfold pairA; omega)
  have run := symRun_sound bH1 code u pc (by
    simp only [Result.obligs,bH1.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x6,a20,a28,am]
    unfold pairA
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  refine ⟨_,run,rfl,SymState.regsPreserved rfl u _,rfl,?_,?_,?_⟩
  · intro a ha hb hd
    rw [Result.toState,SymState.toState_getMem]
    apply memEval_eq_of_ne
    simp only [bH1.res,List.forall_mem_cons,Addr.eval,E.eval,x6,a20,a28,am,
      List.not_mem_nil,false_implies,implies_true,and_true]
    unfold pairA at *
    repeat' constructor
    all_goals intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  · rw [lowAt,show pairA i+40+16*1+8=pairA i+64 by omega,show pairA i+40+16*1=pairA i+56 by omega]
    simp only [Result.toState,SymState.toState_getMem,bH1.res,memEval,Addr.eval,E.eval,x6,a20,a28,am,
      nodeLo0,nd.1,nd.2.1,if_true]
    unfold pairA
    repeat' rw [if_neg (ofNat_ne (by omega) (by omega) (by omega))]
    exact ⟨rfl,rfl⟩
  · simp only [Result.toState,SymState.toState_getMem,bH1.res,memEval,Addr.eval,E.eval,x6,a20,a28,am,
      if_true,BinOp.eval,nd.2.2,Nat.one_ne_zero,↓reduceIte,Addr.toE_eval]
    rfl

theorem root_run (sp : Space src dst) {z : Node} {k : Nat} (hk : k < 3)
    (code : CodeAt image 0x2b14#64 (blk 61 10)) (pc : u.pc = 0x2b14#64)
    (x9 : u.getReg .x9 = W dst) {q : Word}
    (a0 : (q <<< 3) + (q <<< 4) + 18446744073709551184#64 = W (24*k))
    (a8 : (q <<< 3) + (q <<< 4) + 18446744073709551192#64 = W (24*k+8))
    (a16 : (q <<< 3) + (q <<< 4) + 18446744073709551200#64 = W (24*k+16))
    (x16 : u.getReg .x16 = q) (nd : NodeRegs u .x28 .x29 .x30 z) :
    ∃ t, Steps image u 10 10 t ∧ t.pc = (if (q != 20#64) = true then 0x2a24#64 else 0x2b3c#64) ∧
      RegsPreserved [.x6,.x7,.x13] u t ∧ t.getReg .x13 = u.getReg .x13 + 1#64 ∧
      RootWrite dst u t k z := by
  have := sp.dst8
  have := sp.dstHi
  have b0 : (q <<< 3) + (q <<< 4) + W dst + 18446744073709551184#64 = W (dst+24*k) := by
    rw [swap_add,a0,W,W,W,bv_ofNat_add]
  have b8 : (q <<< 3) + (q <<< 4) + W dst + 18446744073709551192#64 = W (dst+24*k+8) := by
    rw [swap_add,a8,W,W,W,bv_ofNat_add,Nat.add_assoc]
  have b16 : (q <<< 3) + (q <<< 4) + W dst + 18446744073709551200#64 = W (dst+24*k+16) := by
    rw [swap_add,a16,W,W,W,bv_ofNat_add,Nat.add_assoc]
  have run := symRun_sound bRoot code u pc (by
    simp only [Result.obligs,bRoot.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,x9,x16]
    change accessValid ((q <<< 3) + (q <<< 4) + W dst + 18446744073709551200#64) 8 = true ∧
      accessValid ((q <<< 3) + (q <<< 4) + W dst + 18446744073709551192#64) 8 = true ∧
      accessValid ((q <<< 3) + (q <<< 4) + W dst + 18446744073709551184#64) 8 = true
    rw [b0,b8,b16]; unfold W
    repeat' first | constructor | exact ofNat_valid (by omega) (by omega))
  refine ⟨_,run,?_,SymState.regsPreserved rfl u _,rfl,?_,?_⟩
  · rw [res_pc,show bRoot.res.pc = E.ite .ne (.reg .x16) (.c 20#64) (.c 10788#64) (.c 11068#64) from rfl]
    simp only [E.eval,CmpOp.eval,x16]
  · intro a ha
    rw [Result.toState,SymState.toState_getMem]
    apply memEval_eq_of_ne
    simp only [bRoot.res,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
      Addr.eval,E.eval,BinOp.eval,x9,x16]
    change a ≠ (q <<< 3) + (q <<< 4) + W dst + 18446744073709551200#64 ∧
      a ≠ (q <<< 3) + (q <<< 4) + W dst + 18446744073709551192#64 ∧
      a ≠ (q <<< 3) + (q <<< 4) + W dst + 18446744073709551184#64
    rw [b0,b8,b16]; unfold W
    repeat' constructor
    all_goals intro eq; have := congrArg BitVec.toNat eq; rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
  · have e0 : ∀ y : Word, (BitVec.ofNat 64 (dst+24*k) = y) = (y = BitVec.ofNat 64 (dst+24*k)) :=
      fun _ => propext eq_comm
    rw [NodeAt,show BitVec.ofNat 64 (dst+24*k) + 8#64 = BitVec.ofNat 64 (dst+24*k+8) from bv_ofNat_add _ _,
      show BitVec.ofNat 64 (dst+24*k) + 16#64 = BitVec.ofNat 64 (dst+24*k+16) from bv_ofNat_add _ _]
    simp only [Result.toState,SymState.toState_getMem,bRoot.res,memEval,Addr.eval,E.eval,BinOp.eval,x9,x16,
      show (3#64 : Word).toNat % 64 = 3 from rfl,show (4#64 : Word).toNat % 64 = 4 from rfl]
    rw [b0,b8,b16,← nd.1,← nd.2.1,← nd.2.2]; unfold W
    have n1 : BitVec.ofNat 64 (dst+24*k) ≠ BitVec.ofNat 64 (dst+24*k+16) := ofNat_ne (by omega) (by omega) (by omega)
    have n2 : BitVec.ofNat 64 (dst+24*k) ≠ BitVec.ofNat 64 (dst+24*k+8) := ofNat_ne (by omega) (by omega) (by omega)
    have n3 : BitVec.ofNat 64 (dst+24*k+8) ≠ BitVec.ofNat 64 (dst+24*k+16) := ofNat_ne (by omega) (by omega) (by omega)
    simp only [n1,n2,n3,if_false,if_true,and_self]


theorem PairWrite.pre {u' : MachineState} {z : Node} {i h : Nat} (p : PairWrite u' t i h z)
    (m : ∀ a, u'.getMem a = u.getMem a) : PairWrite u t i h z :=
  ⟨fun a h1 h2 h3 => (p.mem a h1 h2 h3).trans (m a),p.low,by rw [p.bits,m]⟩

theorem RootWrite.pre {u' : MachineState} {z : Node} {k : Nat} (p : RootWrite dst u' t k z)
    (m : ∀ a, u'.getMem a = u.getMem a) : RootWrite dst u t k z :=
  ⟨fun a h => (p.mem a h).trans (m a),p.node⟩

theorem PairWrite.post {t' : MachineState} {z : Node} {i h : Nat} (p : PairWrite u t i h z)
    (m : ∀ a, t'.getMem a = t.getMem a) : PairWrite u t' i h z :=
  ⟨fun a h1 h2 h3 => (m a).trans (p.mem a h1 h2 h3),by unfold lowAt; rw [m,m]; exact p.low,
    by rw [m]; exact p.bits⟩

theorem one_step (c : Nat) : W c + 1#64 = W (c+1) := bv_ofNat_add _ _

theorem tail_run (sp : Space src dst) (hc : c < (row91 l).size) (md : GoodMode l tr)
    (code : CodeAt image 0x2a20 loopWords) {z : Node} {st : Nat}
    (pc : u.pc = 0x2aa0#64) (x13 : u.getReg .x13 = packHdr0 0 KIND_F_HT l lf c st 0)
    (mode : u.getReg .x8 = anchor l tr) (x9 : u.getReg .x9 = W dst) (x22 : u.getReg .x22 = 0x3600#64)
    (nd : NodeRegs u .x28 .x29 .x30 z) :
    ∃ t, Steps image u (tailS l c) (tailS l c + (if c < (row91 l).plain+6 then 3 else 0)) t ∧
      t.pc = (if c+1 < (row91 l).size then 0x2a24#64 else 0x2b3c#64) ∧
      (c+1 < (row91 l).size → t.getReg .x13 = W (c+1)) ∧
      RegsPreserved walkRegs u t ∧ Saved dst (row91 l) c u t z := by
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  have sz : (row91 l).size = (row91 l).plain+9 := rfl
  obtain ⟨hp7,hbr,hpair,hroot⟩ := tail_ok l c tr md hc
  have s1 := symRun_sound bRec (blk_at code 32 7 (by decide)) u pc trivial
  generalize e1 : bRec.res.toState u = u1 at s1
  have r1 : RegsPreserved [.x6,.x7,.x13,.x16] u u1 := by
    rewrite [← e1]; exact SymState.regsPreserved rfl u _
  have m1 : ∀ a, u1.getMem a = u.getMem a := by rewrite [← e1]; exact SymState.memEq_of_nil rfl u _
  have hc' : (packHdr0 0 KIND_F_HT l lf c st 0 >>> 28) &&& 31#64 = W c := hdr_c _ _ _ _ _ (by omega)
  have k1 : u1.getReg .x13 = W c := by
    rewrite [← e1]; change (u.getReg .x13 >>> 28) &&& 31#64 = _; rw [x13]; exact hc'
  have p7 : u1.getReg .x7 = W (l.val % 2) := by
    rewrite [← e1]; change (u.getReg .x8 &&& 4#64) >>> 2 = _; rw [mode]; exact hp7
  have q16 : u1.getReg .x16 = W c - W (l.val % 2) := by
    rewrite [← e1]
    change ((u.getReg .x13 >>> 28) &&& 31#64) - ((u.getReg .x8 &&& 4#64) >>> 2) = _
    rw [x13,mode,hc',hp7]
  have p1 : u1.pc = if c < (row91 l).plain+6 then 0x2abc#64 else 0x2b14#64 := by
    rewrite [← e1]
    rw [res_pc,show bRec.res.pc = E.ite .ge (.bin .sub (.bin .and (.bin .srl (.reg .x13) (.c 28#64))
      (.c 31#64)) (.bin .srl (.bin .and (.reg .x8) (.c 4#64)) (.c 2#64))) (.c 18#64) (.c 11028#64)
      (.c 10940#64) from rfl]
    simp only [E.eval,CmpOp.eval,BinOp.eval,x13,mode,show (28#64 : Word).toNat % 64 = 28 from rfl,
      show (2#64 : Word).toNat % 64 = 2 from rfl]
    rw [hc',hp7,hbr]
    by_cases h : (row91 l).plain+6 ≤ c
    · simp [h,show ¬ c < (row91 l).plain+6 by omega]
    · simp [h,show c < (row91 l).plain+6 by omega]
  have n1 : NodeRegs u1 .x28 .x29 .x30 z := nrKeep nd r1 (by decide)
  by_cases hcp : c < (row91 l).plain+6
  · rw [if_pos hcp] at p1
    obtain ⟨hx6,hx16⟩ := hpair hcp
    have s2 := symRun_sound bSlot (blk_at code 39 9 (by decide)) u1 p1 trivial
    generalize e2 : bSlot.res.toState u1 = u2 at s2
    have r2 : RegsPreserved [.x6,.x16] u1 u2 := by
      rewrite [← e2]; exact SymState.regsPreserved rfl u1 _
    have m2 : ∀ a, u2.getMem a = u1.getMem a := by rewrite [← e2]; exact SymState.memEq_of_nil rfl u1 _
    have hi : pairIndex (row91 l) c < 10 := by
      have := (row91 l).shape.1; unfold pairIndex; split <;> omega
    have hh : memberIndex (row91 l) c ≤ 1 := by unfold memberIndex; split <;> omega
    have w22 : u1.getReg .x22 = 0x3600#64 := (r1 _ (by decide)).trans x22
    have x6v : u2.getReg .x6 = W (pairA (pairIndex (row91 l) c) + 36*memberIndex (row91 l) c) := by
      rewrite [← e2]
      change (u1.getReg .x13 + (((if BitVec.ult (u1.getReg .x13) 13#64 then 1#64 else 0#64) ^^^ 1#64) &&&
        u1.getReg .x7)) * 36#64 + u1.getReg .x22 = _
      rw [k1,p7,hx6,w22,W,W,show (0x3600#64 : Word) = BitVec.ofNat 64 0x3600 from rfl,bv_ofNat_add]
      unfold pairA; congr 1; omega
    have p2 : u2.pc = if memberIndex (row91 l) c = 0 then 0x2ae0#64 else 0x2af4#64 := by
      rewrite [← e2]
      rw [res_pc,show bSlot.res.pc = E.ite .ne (.bin .and (.bin .add (.reg .x13) (.bin .and (.bin .xor
        (.bin .sltu (.reg .x13) (.c 13#64)) (.c 1#64)) (.reg .x7))) (.c 1#64)) (.c 0#64) (.c 10996#64)
        (.c 10976#64) from rfl]
      simp only [E.eval,CmpOp.eval,BinOp.eval,k1,p7]
      have hx16' : (W c + (((if (W c).ult 13#64 = true then 1 else 0) ^^^ 1#64) &&& W (l.val % 2))) &&& 1#64 =
        W (memberIndex (row91 l) c) := hx16
      rw [hx16']
      interval_cases (memberIndex (row91 l) c) <;> rfl
    have n2 : NodeRegs u2 .x28 .x29 .x30 z := nrKeep n1 r2 (by decide)
    have more : c+1 < (row91 l).size := by omega
    have k2 : u2.getReg .x13 = W c := (r2 _ (by decide)).trans k1
    by_cases h0 : memberIndex (row91 l) c = 0
    · rw [if_pos h0] at p2
      rw [h0,Nat.mul_zero,Nat.add_zero] at x6v
      obtain ⟨u3,s3,p3,r3,pw⟩ := h0_run hi (blk_at code 48 5 (by decide)) p2 x6v n2
      have s4 := symRun_sound bNext (blk_at code 59 2 (by decide)) u3 p3 trivial
      have ts : tailS l c = 7 + (9 + (5 + 2)) := by unfold tailS; rw [if_pos hcp,if_pos h0]
      refine ⟨_,(s1.trans (s2.trans (s3.trans s4))).of_eq ts.symm (by rw [ts,if_pos hcp]; rfl),
        by rw [if_pos more]; rfl,fun _ => ?_,?_,?_⟩
      · change u3.getReg .x13 + 1#64 = _
        rw [r3 _ (by decide),k2,one_step]
      · exact r1.trans (RegsPreserved.trans (c := [.x6,.x16,.x30,.x13]) r2
          (RegsPreserved.trans (c := [.x30,.x13]) r3 (SymState.regsPreserved (clob := [.x13]) rfl u3 _)
            (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)
      · rw [Saved,if_pos hcp,h0]
        exact PairWrite.post (PairWrite.pre pw (fun a => (m2 a).trans (m1 a)))
          (SymState.memEq_of_nil rfl u3 _)
    · have h1 : memberIndex (row91 l) c = 1 := by omega
      rw [if_neg h0] at p2
      rw [h1,Nat.mul_one] at x6v
      obtain ⟨u3,s3,p3,r3,k3,pw⟩ := h1_run hi (blk_at code 53 8 (by decide)) p2 x6v n2
      have ts : tailS l c = 7 + (9 + 8) := by unfold tailS; rw [if_pos hcp,if_neg h0]
      refine ⟨_,(s1.trans (s2.trans s3)).of_eq ts.symm (by rw [ts,if_pos hcp]; rfl),
        by rw [if_pos more]; exact p3,fun _ => by rw [k3,k2,one_step],?_,?_⟩
      · exact r1.trans (RegsPreserved.trans (c := [.x6,.x16,.x7,.x13,.x30]) r2 r3 (by decide) (by decide))
          (by decide) (by decide)
      · rw [Saved,if_pos hcp,h1]
        exact PairWrite.pre pw (fun a => (m2 a).trans (m1 a))
  · rw [if_neg hcp] at p1
    obtain ⟨a0,a8,a16,last⟩ := hroot (by omega)
    have hk : c-((row91 l).plain+6) < 3 := by omega
    obtain ⟨u2,s2,p2,r2,k2,rw2⟩ := root_run sp hk (blk_at code 61 10 (by decide)) p1
      ((r1 _ (by decide)).trans x9) a0 a8 a16 q16 n1
    have ts : tailS l c = 7 + 10 := by unfold tailS; rw [if_neg hcp]
    refine ⟨u2,(s1.trans s2).of_eq ts.symm (by rw [ts,if_neg hcp]; rfl),?_,fun _ => by rw [k2,k1,one_step],
      r1.trans r2 (by decide) (by decide),?_⟩
    · rw [p2,last]; by_cases h : c+1 < (row91 l).size <;> simp [h]
    · rw [Saved,if_neg hcp]
      exact RootWrite.pre rw2 m1

theorem walk13 {st : Nat} {z : Node} (sp : Space src dst) (hlo : lf < 1024) (hc : c < (row91 l).size)
    (link : CodeAt image base (loop l c))
    (height : st + n = (row91 l).top c) (hi : i+n < limit l)
    (g : GenAt l tree lf src dst x c v s) (cur : Cursor l i s)
    (h : WalkAt (entry base l n) l lf c st n z s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c n st z) (cost l c i n).steps
      fun t a k => t.pc = next base (loop l c) ∧ t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st+n) 0 ∧
        NodeRegs t .x28 .x29 .x30 (a ((row91 l).top c)) ∧ GenAt l tree lf src dst x c v t ∧
        Trace.Move l dst i (i+n+1) s t ∧ (∀ j ≤ n, Point l (i+n+1) (i+j) t (a (st+j))) ∧
        k = cost l c i n := by
  obtain ⟨first,tail⟩ := split_code link
  obtain ⟨body,last⟩ := split_code tail
  induction n generalizing st s z i with
  | zero =>
    have pc : s.pc = next (headPC base l) (bodyCode (plainAt l c) (some (isTop l))) := by
      rw [h.pc]; unfold loopPC entry resumePC
      rw [if_pos rfl,if_pos rfl]
      cases plainAt l c <;> rfl
    obtain ⟨t,k,run,pt,hk,q⟩ := put_run (i := i) hi last pc h.regs cur
    rw [S54F.Row.walkM]
    refine (SimRun.of_steps_val (fun _ : Nat => z) run).conseq (by simp [cost]; omega) ?_
    rintro u a k' ⟨rfl,rfl,rfl⟩ _
    refine ⟨?_,(q.regs .x13 (by decide)).trans h.x13,nrKeep h.regs q.regs (by decide),q.retain sp hc.le g,q.move,?_,?_⟩
    · rw [loop,next_append,next_append]; exact pt
    · intro j hj
      obtain rfl : j = 0 := by omega
      exact q.point
    · simp [cost]; omega
  | succ n ih =>
    rw [entry_pos] at h
    obtain ⟨t,k,run,pt,hk,q⟩ := put_run (by omega : i < limit l) first h.pc h.regs cur
    have gt := q.retain sp hc.le g
    have one := body_step l (tabBounds l) (bodyAt body) hlo hc height gt.bufs (advance_walk q pt h)
    have mid {u : MachineState} (f : WalkFrame l c t u) :
        GenAt l tree lf src dst x c v u ∧ Trace.Move l dst (i+1) (i+1) t u :=
      ⟨retain sp hc.le gt (f.1.mono (by decide))
        (f.mem.mono (fun _ ha _ hr => ha _ (List.mem_cons_of_mem _ hr))) (BuffersBase.keep (tabBounds l) gt.bufs f) f.padding,
       move_same sp q.cursor (by omega) f.1
        (f.mem.mono (fun _ ha _ hr => ha _ (List.mem_cons_of_mem _ hr)))⟩
    have endEq : i+1+n+1 = i+(n+1)+1 := by omega
    have mono := put_mono l (show i+1 ≤ i+1+n+1 by omega)
    rw [S54F.Row.walkM]
    refine ((SimRun.steps_then run one).bind (fun u ans _ hu _ =>
      simMapBind (ih (st := st+1) (i := i+1) (by omega) (by omega)
        (mid hu.choose_spec.1.2.1).1 (mid hu.choose_spec.1.2.1).2.cursor hu.choose_spec.1.1)
        (fun a j => if j = st then z else a j))).conseq
        (by simp only [cost,Nat.mul_succ,endEq] at mono ⊢; omega) ?_
    rintro y _ k' ⟨u,ans,_,_,⟨_,⟨_,f,rfl⟩,_,rfl⟩,_,⟨a,⟨py,y13,ny,gy,m,pts,rfl⟩,rfl⟩,_,rfl⟩ _
    have mu := (mid f).2
    rw [← endEq]
    refine ⟨py,by rw [show st+(n+1) = st+1+n by omega]; exact y13,
      by simpa only [if_neg (show (row91 l).top c ≠ st by omega)] using ny,gy,(q.move.trans mu).trans m,?_,?_⟩
    · rintro (_|j) hj
      · simp only [Nat.add_zero,if_true]
        exact (mu.trans m).keep i (by omega) z q.point
      · dsimp only
        rw [if_neg (by omega),show i+j.succ = i+1+j by omega,show st+j.succ = st+1+j by omega]
        exact pts j (by omega)
    · simp only [cost,ExecCost.add,Nat.mul_succ,endEq,ExecCost.mk.injEq] at mono ⊢
      omega

theorem run13 (l : Fin 4) (c : Nat)
    (valid : Site tab l) (link : CodeAt image base (loopCode (plainAt l c))) {tree lf : Nat} {v : S54F.Table}
    (hlo : lf < 1024) (hc : c < (row91 l).size) (n st : Nat) (height : st + n = (row91 l).top c)
    {s : MachineState} {x : Node} (b : BuffersBase tab l tree c v s) (h : WalkAtBase tab base l lf c st n x s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c n st x) (stepsPer (plainAt l c)*n)
      fun t w k => t.pc = exitPC base (plainAt l c) ∧ t.getReg .x13 = packHdr0 0 KIND_F_HT l lf c (st+n) 0 ∧
        NodeRegs t .x28 .x29 .x30 (w ((row91 l).top c)) ∧ WalkFrame l c s t ∧
        k = ⟨stepsPer (plainAt l c)*n,cyclesPer (plainAt l c)*n,n,n⟩ := by
  have code := loopAt link
  induction n generalizing st s x with
  | zero =>
    rw [S54F.Row.walkM,Nat.mul_zero]
    refine (SimRun.of_steps_val (fun _ : Nat => x) (Steps.refl s)).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    exact ⟨h.pc,h.x13,h.regs,⟨RegsPreserved.refl _ _,fun _ _ => rfl⟩,by simp⟩
  | succ n ih =>
    rw [S54F.Row.walkM]
    refine ((walk_step_base l valid code hlo hc height b h).bind (fun t a _ ht _ =>
      simMapBind (ih (st+1) (by omega) (b.keep valid ht.2.1) ht.1)
        (fun w i => if i = st then x else w i))).conseq (by rw [Nat.mul_succ,Nat.add_comm]) ?_
    rintro u _ k ⟨t,a,k1,k2,⟨_,f1,rfl⟩,_,⟨w,⟨pu,u13,nu,f2,rfl⟩,rfl⟩,_,rfl⟩ _
    simp only [if_neg (show (row91 l).top c ≠ st by omega)]
    refine ⟨pu,by rw [show st+(n+1) = st+1+n by omega]; exact u13,nu,f1.trans f2,?_⟩
    simp only [ExecCost.add,Nat.mul_succ,Nat.add_comm 1]
    rw [Nat.add_comm (stepsPer _), Nat.add_comm (cyclesPer _)]


theorem gen_congr {s t : MachineState} (g : GenAtBase tab l tree lf src dst x c v s)
    (hr : RegsPreserved walkRegs s t) (m : ∀ a, t.getMem a = s.getMem a) :
    GenAtBase tab l tree lf src dst x c v t := by
  have node (a : Word) (y : Node) (h : NodeAt s a y) : NodeAt t a y := by
    unfold NodeAt at *
    rw [m,m,m]; exact h
  have bu : BuffersBase tab l tree c v t := by
    have h := g.bufs
    refine ⟨fun i hi => (m _).trans (h.ro i hi),(m _).trans h.treeWord,
      fun hc i hi => (m _).trans (h.zeros hc i hi),?_⟩
    intro i hi
    have p := h.pairs i hi
    refine ⟨(m _).trans p.treeWord,?_,?_,fun a => (m _).trans (p.bits a)⟩
    · intro a
      exact ⟨(m _).trans (p.fst a).1,(m _).trans (p.fst a).2⟩
    · intro a
      exact ⟨(m _).trans (p.snd a).1,(m _).trans (p.snd a).2⟩
  exact ⟨fun i hi => node _ _ (g.inputs i hi),bu,
    fun i hi => (m _).trans (g.zeros i hi),fun i hi => node _ _ (g.outs i hi),
    (hr _ (by decide)).trans g.x5,(hr _ (by decide)).trans g.x9,(hr _ (by decide)).trans g.x11,
    (hr _ (by decide)).trans g.x12,(hr _ (by decide)).trans g.x21,(hr _ (by decide)).trans g.x22,
    (hr _ (by decide)).trans g.x23,(hr _ (by decide)).trans g.x24,(hr _ (by decide)).trans g.x25,
    (hr _ (by decide)).trans g.x26,(hr _ (by decide)).trans g.x27⟩

theorem weaken' (h : Trace.Move l dst i j s t) : Move l dst i j s t :=
  ⟨h.regs.mono (by decide),h.mem,h.cursor,h.keep,h.le⟩

theorem back_code (code : CodeAt image 0x2a20 loopWords) : jumpAt image 0x2a98#64 0x2aa0#64 := by
  have h := blk_at (pc := 0x2a98#64) code 30 1 (by decide)
  rwa [show blk 30 1 = [goWord 0x2a98#64 0x2aa0#64] by decide] at h

theorem back_run (code : CodeAt image 0x2a20 loopWords) {y : MachineState} {p : Bool}
    (link : CodeAt image base ret) (py : y.pc = base) (r4 : y.getReg .x4 = retPC p) :
    Steps image y (1 + (if p then 1 else 0)) (1 + (if p then 1 else 0)) (y.setPC 0x2aa0#64) := by
  have retpc : y.getReg .x4 &&& ~~~1#64 = retPC p := by rw [r4]; cases p <;> rfl
  have rb := retpc ▸ return_step link py
  cases p
  · exact rb
  · have ok : JumpOK 0x2a98#64 0x2aa0#64 := by decide
    exact rb.trans (jump_run ok (back_code code) rfl)

theorem chain_run (sp : Space src dst) (hlo : lf < 1024) (hc : c < (row91 l).size)
    (bankAt : Sites image) (code : CodeAt image 0x2a20 loopWords)
    (mode : s.getReg .x8 = saved l) (pc : s.pc = 0x2a24#64) (x13 : s.getReg .x13 = W c)
    (hi : i+(row91 l).top c < limit l)
    (g : GenAt l tree lf src dst x c v s) (cur : Cursor l i s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c ((row91 l).top c)
      ((row91 l).start (row91 l).top c) (x c)) (fee l i c).steps fun t w k =>
      t.pc = (if c+1 < (row91 l).size then 0x2a24#64 else 0x2b3c#64) ∧
      (c+1 < (row91 l).size → t.getReg .x13 = W (c+1)) ∧
      GenAt l tree lf src dst x (c+1) (Function.update v c w) t ∧
      Move l dst i (i+(row91 l).top c+1) s t ∧
      (∀ j < htWidth l c, Point l (i+(row91 l).top c+1) (i+j) t (w j)) ∧ k = fee l i c := by
  obtain ⟨body,back⟩ := split_code (bankAt.traceBody l c)
  obtain ⟨u,run,wu,ru,mu⟩ := head_run (tr := true) sp hlo hc (Or.inl rfl) bankAt code pc x13 mode g
  let a := s.setReg .x4 (retPC (plainAt l c))
  have fr : WalkFrame l c a u := ⟨ru,fun j _ => mu j⟩
  have ga := linkedGen (retPC (plainAt l c)) g
  have gu := retain sp hc.le ga (ru.mono (by decide)) (fun j _ => mu j)
    (ga.bufs.keep (tabBounds l) fr) fr.padding
  have mv := linkedMove (dst := dst) (retPC (plainAt l c)) cur
  have m := move_same sp mv.cursor (by omega) ru (fun j _ => mu j)
  have nz : (row91 l).top c ≠ 0 := by
    have := (row91 l).shape.2.2.1
    unfold S54F.Row.top S54F.Row.width; split <;> omega
  have eq (b : Word) : entry b l ((row91 l).top c) = b := by
    generalize (row91 l).top c = n at *
    cases n
    · contradiction
    · exact entry_pos
  have walk := walk13 sp hlo hc body (st := 0) (Nat.zero_add _) hi gu m.cursor (by rw [eq]; exact wu)
  rw [S54F.Row.start,Nat.sub_self]
  refine SimRun.conseq ((SimRun.steps_then run walk).then_steps_var
    (M := 1 + (if plainAt l c then 1 else 0) + tailS l c) ?_)
    (by simp only [fee,loopS,ExecCost.add]; omega) (fun _ _ _ h _ => h)
  rintro y w k ⟨_,⟨py,y13,node,gy,my,pts,rfl⟩,_,rfl⟩ _
  have r4 : y.getReg .x4 = retPC (plainAt l c) := by
    rw [my.regs .x4 (by decide),ru .x4 (by decide)]
    exact MachineState.getReg_setReg_eq (by decide)
  have rb := back_run code back py r4
  let y2 := y.setPC 0x2aa0#64
  have x8 : y2.getReg .x8 = anchor l true := by
    change y.getReg .x8 = _
    rw [my.regs .x8 (by decide),ru .x8 (by decide)]
    exact mode
  have nd : NodeRegs y2 .x28 .x29 .x30 (w ((row91 l).top c)) := by simpa [NodeRegs,y2] using node
  have gy2 := leave_gen 0x2aa0#64 gy
  obtain ⟨t,st,pt,t13,rt,out⟩ := tail_run (tr := true) (lf := lf) sp hc (Or.inl rfl) code
    (show y2.pc = 0x2aa0#64 from rfl) (by change y.getReg .x13 = _; exact y13) x8 gy2.x9 gy2.x22 nd
  have mr : Trace.Move l dst (i+0+(row91 l).top c+1) (i+0+(row91 l).top c+1) y y2 :=
    move_same sp my.cursor (by omega) (by intro r _; rfl) (fun _ _ => rfl)
  have mt := move_same sp mr.cursor (by omega) rt (Saved.frame sp out hc).1
  refine ⟨_,_,_,le_rfl,rb.trans st,⟨pt,t13,
    GenAtBase.advance (tabBounds l) sp hc gy2 ⟨RegsPreserved.refl _ _,fun _ _ => rfl⟩ rt out,
    by simpa using ((mv.trans (weaken' m)).trans (weaken' my)).trans (weaken' (mr.trans mt)),?_,?_⟩⟩
  · intro j hj
    rw [← width] at hj
    exact (mr.trans mt).keep _ (by omega) _ (by simpa using pts j (by omega))
  · simp only [fee,loopS,loopC,ExecCost.add,ExecCost.mk.injEq]
    split_ifs <;> omega

theorem ordinary_chain (valid : Site tab l) (space : Space src dst)
    (hlo : lf < 1024) (hc : c < (row91 l).size)
    (bankAt : Sites image) (code : CodeAt image 0x2a20 loopWords)
    (low : l.val < 3) (mode : s.getReg .x8 = ordinary l) (pc : s.pc = 0x2a24#64) (x13 : s.getReg .x13 = W c)
    (h : GenAtBase tab l tree lf src dst x c v s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c ((row91 l).top c)
      ((row91 l).start (row91 l).top c) (x c)) (plainFee l c).steps fun t w k =>
      t.pc = (if c+1 < (row91 l).size then 0x2a24#64 else 0x2b3c#64) ∧
      (c+1 < (row91 l).size → t.getReg .x13 = W (c+1)) ∧
      GenAtBase tab l tree lf src dst x (c+1) (Function.update v c w) t ∧
      RegsPreserved clob s t ∧ MemEqOutside (genRange dst) s t ∧ k = plainFee l c := by
  obtain ⟨body,back⟩ := split_code (bankAt.ordinaryBody (plainAt l c))
  obtain ⟨u,run,wu,ru,mu⟩ := head_run (tr := false) space hlo hc (Or.inr low) bankAt code pc x13 mode h
  let a := s.setReg .x4 (retPC (plainAt l c))
  have fr : WalkFrame l c a u := ⟨ru,fun j _ => mu j⟩
  have ga := linkedGen (retPC (plainAt l c)) h
  have walk := run13 l c valid body (tree := tree) hlo hc ((row91 l).top c) 0 (Nat.zero_add _)
    (ga.bufs.keep valid fr) wu
  rw [S54F.Row.start,Nat.sub_self]
  have g1 := loopS_ge l c
  have g2 := loopC_ge l c
  refine SimRun.conseq ((SimRun.steps_then run walk).then_steps_var
    (M := 1 + (if plainAt l c then 1 else 0) + tailS l c) ?_)
    (by simp only [plainFee,charge,loopS,ExecCost.add] at g1 ⊢; omega) (fun _ _ _ h _ => h)
  rintro y w _ ⟨_,⟨py,y13,node,fy,rfl⟩,_,rfl⟩ _
  have f := fr.trans fy
  have r4 : y.getReg .x4 = retPC (plainAt l c) := by
    rw [f.1 .x4 (by decide)]
    exact MachineState.getReg_setReg_eq (by decide)
  have py' : y.pc = next (if plainAt l c then 0x26fc#64 else 0x2748#64) (loopCode (plainAt l c)) := by
    rw [py]; cases plainAt l c <;> rfl
  have rb := back_run code back py' r4
  let y2 := y.setPC 0x2aa0#64
  have x8 : y2.getReg .x8 = anchor l false := by
    change y.getReg .x8 = _
    rw [f.1 .x8 (by decide)]
    exact mode
  have nd : NodeRegs y2 .x28 .x29 .x30 (w ((row91 l).top c)) := by simpa [NodeRegs,y2] using node
  obtain ⟨t,st,pt,t13,rg,out⟩ := tail_run (tr := false) (lf := lf) space hc (Or.inr low) code
    (show y2.pc = 0x2aa0#64 from rfl) (by change y.getReg .x13 = _; exact y13) x8
    ((f.1 .x9 (by decide)).trans ga.x9) ((f.1 .x22 (by decide)).trans ga.x22) nd
  have f' : WalkFrame l c a y2 := ⟨f.1,fun i h => f.2 i h⟩
  refine ⟨_,_,_,le_rfl,rb.trans st,⟨pt,t13,ga.advance valid space hc f' rg out,?_,?_,?_⟩⟩
  · exact (linkedMode s (retPC (plainAt l c))).trans
      (f'.1.trans (c := walkRegs) rg (fun _ z => z) (fun _ z => z)) (by decide) (by decide)
  · exact (f'.mem.mono (fun _ ha r hr => ha r (List.mem_cons_of_mem _ hr))).trans
      (Saved.frame space out hc).1
  · simp only [plainFee,charge,loopS,loopC,ExecCost.add,ExecCost.mk.injEq] at g1 g2 ⊢
    split_ifs at g1 g2 ⊢ <;> omega


theorem ent_run (code : CodeAt image 0x2a20 loopWords) (pc : s.pc = 0x2a20#64) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = 0x2a24#64 ∧ t.getReg .x13 = W 0 ∧
      RegsPreserved walkRegs s t ∧ ∀ a, t.getMem a = s.getMem a :=
  ⟨_,symRun_sound bEnt (blk_at code 0 1 (by decide)) s pc trivial,rfl,rfl,
    SymState.regsPreserved rfl s _,SymState.memEq_of_nil rfl s _⟩

theorem loop_end : next 0x2a20#64 loopWords = 0x2b3c#64 := by decide

theorem prefix_run (sp : Space src dst) (hlo : lf < 1024)
    (sites : Sites image) (code : CodeAt image 0x2a20 loopWords) (mode : s.getReg .x8 = saved l)
    (pc : s.pc = 0x2a20#64) (g : GenAt l tree lf src dst x 0 (fun _ _ => 0) s)
    (cur : Cursor l i s) (hc : c ≤ (row91 l).size) (hi : i+offset l c ≤ limit l) :
    SimRun image s ((row91 l).runM (address tree lf) (row91 l).top x c) (bodyPrice l i c).steps
      fun t v k => (c < (row91 l).size → t.pc = 0x2a24#64 ∧ t.getReg .x13 = W c) ∧
        (c = (row91 l).size → t.pc = 0x2b3c#64) ∧
        t.getReg .x8 = saved l ∧ GenAt l tree lf src dst x c v t ∧
        Move l dst i (i+offset l c) s t ∧
        (∀ a < c, ∀ j < htWidth l a, Point l (i+offset l c) (i+offset l a+j) t (v a j)) ∧
        k = bodyPrice l i c := by
  induction c with
  | zero =>
    rw [S54F.Row.runM]
    have zero : bodyPrice l i 0 = ⟨1,1,0,0⟩ := by simp [bodyPrice,total,offset,extraS,extraC,ExecCost.add]
    rw [zero]
    obtain ⟨t0,s0,p0,k0,r0,m0⟩ := ent_run code pc
    refine (SimRun.of_steps_val (fun _ _ : Nat => (0 : Node)) s0).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    have mv := move_same sp cur (by simp [offset] at hi; omega) r0 (fun j _ => m0 j)
    refine ⟨fun _ => ⟨p0,k0⟩,fun h => absurd h (by have := (row91 l).shape.1; unfold S54F.Row.size; omega),
      (r0 _ (by decide)).trans mode,gen_congr g r0 m0,by simpa [offset] using weaken' mv,
      fun _ h => False.elim (by omega),rfl⟩
  | succ c ih =>
    rw [S54F.Row.runM,price_succ,offset,← Nat.add_assoc,← Nat.add_assoc]
    rw [offset] at hi
    refine ((ih (by omega) (by omega)).bind (fun t v _ h _ =>
      simMapBind (chain_run sp hlo hc sites code h.2.2.1 (h.1 (by omega)).1 (h.1 (by omega)).2
        (by omega) h.2.2.2.1 h.2.2.2.2.1.cursor)
        (fun w => Function.update v c w))).conseq le_rfl ?_
    rintro u _ k ⟨t,v,k1,k2,⟨_,_,x8,_,m,prev,rfl⟩,_,⟨w,⟨p,p13,g',m',pts,rfl⟩,rfl⟩,_,rfl⟩ _
    refine ⟨fun h => ⟨by rw [p,if_pos h],p13 h⟩,fun h => by rw [p,if_neg (by omega)],
      (m'.regs .x8 (by decide)).trans x8,g',m.trans m',?_,rfl⟩
    intro a ha j hj
    by_cases h : a = c
    · subst a
      rw [Function.update_self]
      exact pts j hj
    rw [Function.update_of_ne h]
    have earlier := offset_mono l (show a+1 ≤ c by omega)
    rw [offset] at earlier
    rw [← width] at hj
    exact m'.keep _ (by omega) _ (prev a (by omega) j (by rwa [width] at hj))

theorem leaf_run {co : List Nat} (sp : Space src dst) (hlo : lf < htN l)
    (sites : Sites image) (origin : base = core l) (mode : s.getReg .x8 = saved l)
    (link : CodeAt image base (leafCode l)) (pc : s.pc = base)
    (g : GenAt l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s)
    (cur : Cursor l (first l lf) s) :
    SimRun image s (htLeafM l tree lf co true) (bodyPrice l (first l lf) (row91 l).size).steps
      fun t y k => t.pc = next base (leafCode l) ∧ y.1.length = 3 ∧
        (∀ i < 3, NodeAt t (W (dst+24*i)) (y.1.getD i 0)) ∧
        Buffers l tree 0 (fun _ _ => 0) t ∧ Move l dst (first l lf) (afterLeaf l lf) s t ∧
        Recorded l lf y.2 t ∧ k = bodyPrice l (first l lf) (row91 l).size := by
  subst origin
  have bound : lf < 1024 := hlo.trans_le (by fin_cases l <;> decide)
  have size : (row91 l).size = htL l := (row91 l).shape.2.1
  have hi : first l lf + offset l (row91 l).size ≤ limit l := by
    rw [count,first,limit]
    split
    next h =>
      have : l = 3 := Fin.ext (of_decide_eq_true h)
      subst l
      change lf < 412 at hlo
      change lf*946+946 ≤ 389752
      omega
    · simp
  rw [generate_eq]
  refine (simMapBind (prefix_run sp bound sites link mode pc g cur le_rfl hi) _).conseq le_rfl ?_
  rintro t y k ⟨v,⟨_,pt,_,g',m,p,e⟩,rfl⟩ _
  rw [count] at m p
  refine ⟨(pt rfl).trans loop_end.symm,rfl,?_,g'.restart,m,⟨?_,?_,?_⟩,e⟩
  · intro j hj
    have nd := g'.outs j (by unfold S54F.Row.size; omega)
    interval_cases j <;> exact nd
  · simp [Scheme.saved]
  · intro c hc
    change ((Scheme.saved l v).getD c []).length = _
    rw [saved_chain v hc]; simp
  · intro c hc j hj
    change Point _ _ _ _ (((Scheme.saved l v).getD c []).getD j 0)
    rw [saved_chain v hc]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range,hj,if_true,
      Option.map_some,Option.getD_some]
    exact p c (by omega) j hj

theorem ordinary_prefix (valid : Site tab l) (space : Space src dst) (hlo : lf < 1024)
    (sites : Sites image) (code : CodeAt image 0x2a20 loopWords) (low : l.val < 3)
    (mode : s.getReg .x8 = ordinary l)
    (pc : s.pc = 0x2a20#64) (h : GenAtBase tab l tree lf src dst x 0 (fun _ _ => 0) s)
    (c : Nat) (hc : c ≤ (row91 l).size) :
    SimRun image s ((row91 l).runM (address tree lf) (row91 l).top x c) (plainPrice l c).steps
      fun t v k => (c < (row91 l).size → t.pc = 0x2a24#64 ∧ t.getReg .x13 = W c) ∧
        (c = (row91 l).size → t.pc = 0x2b3c#64) ∧ t.getReg .x8 = ordinary l ∧
        GenAtBase tab l tree lf src dst x c v t ∧
        RegsPreserved clob s t ∧ MemEqOutside (genRange dst) s t ∧ k = plainPrice l c := by
  induction c with
  | zero =>
    rw [S54F.Row.runM,show plainPrice l 0 = ⟨1,1,0,0⟩ by simp [plainPrice,total,extraS,extraC,ExecCost.add]]
    obtain ⟨t0,s0,p0,k0,r0,m0⟩ := ent_run code pc
    refine (SimRun.of_steps_val (fun _ _ : Nat => (0 : Node)) s0).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    exact ⟨fun _ => ⟨p0,k0⟩,fun e => absurd e (by have := (row91 l).shape.1; unfold S54F.Row.size; omega),
      (r0 _ (by decide)).trans mode,gen_congr h r0 m0,r0.mono (by decide),fun a _ => m0 a,rfl⟩
  | succ c ih =>
    rw [S54F.Row.runM,plainPrice_succ]
    refine ((ih (by omega)).bind (fun t v _ ht _ =>
      simMapBind (ordinary_chain valid space hlo (by omega) sites code low ht.2.2.1 (ht.1 (by omega)).1
        (ht.1 (by omega)).2 ht.2.2.2.1) (fun w => Function.update v c w))).conseq le_rfl ?_
    rintro u _ k ⟨t,v,k1,k2,⟨_,_,x8,_,r1,m1,rfl⟩,_,⟨w,⟨p,p13,h',r2,m2,rfl⟩,rfl⟩,_,rfl⟩ _
    exact ⟨fun e => ⟨by rw [p,if_pos e],p13 e⟩,fun e => by rw [p,if_neg (by omega)],
      (r2 .x8 (by decide)).trans x8,h',r1.trans r2 (fun _ z => z) (fun _ z => z),m1.trans m2,rfl⟩

theorem ordinary_leaf (valid : Site tab l) {co : List Nat} (space : Space src dst) (hlo : lf < 1024)
    (sites : Sites image) (origin : base = core l) (low : l.val < 3) (mode : s.getReg .x8 = ordinary l)
    (link : CodeAt image base (leafCode l)) (pc : s.pc = base)
    (h : GenAtBase tab l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s) :
    SimRun image s (htLeafM l tree lf co false) (plainPrice l (row91 l).size).steps fun t y k =>
      t.pc = next base (leafCode l) ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase tab l tree 0 (fun _ _ => 0) t ∧ RegsPreserved clob s t ∧
      MemEqOutside (genRange dst) s t ∧ k = plainPrice l (row91 l).size := by
  subst origin
  rw [generate_eq]
  refine (simMapBind (ordinary_prefix valid space hlo sites link low mode pc h _ le_rfl) _).conseq le_rfl ?_
  rintro t y k ⟨v,⟨_,p,_,g,r,m,e⟩,rfl⟩ _
  refine ⟨(p rfl).trans loop_end.symm,rfl,rfl,?_,g.restart,r,m,e⟩
  intro i hi
  have endAt := g.outs i (by unfold S54F.Row.size; omega)
  interval_cases i <;> exact endAt

end Trace.Compact
end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine
