-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RootCovered
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RankRestNat
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RankPick0
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RankPick1
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.RankPick2

set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 2000000
set_option maxRecDepth 110000
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
def index (f g h : Nat):=whichOrdinary (f%15489377280) (g%19770609664) (h%570306048)
def indexed (f g h j : Nat) :=
 if j<2 then (f%15489377280)/(5265*1088*52^j)%52
 else if j<8 then (g%19770609664)/52^(j-2)%52
 else ((h%570306048)%7311616)/52^(j-8)%52
theorem inner {v x n i : Nat} (h : v%52^n=x) (hi : i<n) :
    v/52^i%52=x/52^i%52:=by
  have dv : 52^i*52 ∣ 52^n:=by
    rw [← Nat.pow_succ]
    exact Nat.pow_dvd_pow 52 hi
  rw [← h,← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ dv]
theorem index_match (f g h j : Nat) :
   index f g h / 52^j % 52=indexed f g h j:=by
 let A:=(f%15489377280)/5265/1088
 let B:=g%19770609664
 let C:=(h%570306048)%7311616
 have ha : A<52^2:=by unfold A;omega
 have hb : B<52^6:=by unfold B;omega
 have lo : index f g h % 52^2=A:=takeLow ha (B+52^6*C)
 have mid : index f g h / 52^2=B+52^6*C:=takeHigh ha (B+52^6*C)
 unfold indexed
 split
 · rename_i lt
   rw [inner lo lt]
   unfold A
   rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_assoc]
 next ge =>
   split
   · rename_i lt
     have low : (B+52^6*C)%52^6=B:=takeLow hb C
     have e : 52^j=52^2*52^(j-2):=by rw [←Nat.pow_add,show 2+(j-2)=j by omega]
     rw [e,←Nat.div_div_eq_div_mul,mid,inner low (by omega)]
   · rename_i ge'
     have high : (B+52^6*C)/52^6=C:=takeHigh hb C
     have e : 52^j=52^2*52^6*52^(j-8):=by
       rw [←Nat.pow_add,←Nat.pow_add,show 2+6+(j-8)=j by omega]
     rw [e,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,mid,high]
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
def strip (d : Draw) (i : Nat) :=
 if i=0 then rootWord (guard d) d.root.val
 else if i=13 then terminalWord d else ordinaryTriple d (i-1)
def payload (d : Draw) : Payload:=fun i=>word (foldDigits (strip d i))
def Short (xs : List Nat) := ∀ k < xs.length,xs.getD k 0 < 16
theorem fold_spec {xs : List Nat} (h : Short xs) :
    foldDigits xs < 16^xs.length ∧ ∀ i < xs.length,foldDigits xs / 16^i % 16=xs.getD i 0:=by
  induction xs with
  | nil=>simp [foldDigits]
  | cons x xs ih =>
    have hx:=h 0 (by simp)
    rw [List.getD_cons_zero] at hx
    have th : Short xs:=by
      intro k hk
      exact h (k+1) (by simp [hk])
    obtain ⟨b,a⟩:=ih th
    simp only [foldDigits,List.length_cons]
    refine ⟨?_,?_⟩
    · rw [Nat.pow_succ];omega
    intro i hi
    cases i with
    | zero =>
      rw [Nat.pow_zero,Nat.div_one,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx,List.getD_cons_zero]
    | succ i =>
      have div : (x+16*foldDigits xs)/16=foldDigits xs:=by omega
      rw [Nat.pow_succ,Nat.mul_comm _ 16,← Nat.div_div_eq_div_mul,div,List.getD_cons_succ]
      exact a i (by omega)
theorem root_len (d : Draw) :
  (strip d 0).length=6∧Short (strip d 0):=by
 refine ⟨(rootWord_spec _ d.root).1,?_⟩
 intro k _
 exact Nat.lt_of_le_of_lt (rootDigit_le d k) (by decide)
def nice (n : Nat) (xs : List Nat) :=
 xs.length == n && (List.range n).all (fun k=>decide (xs.getD k 0 < 16))
theorem nice_ok {xs : List Nat} {n : Nat} (h : nice n xs=true) :
    xs.length=n∧Short xs:=by
  simp only [nice,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1,fun i hi=>of_decide_eq_true (List.all_eq_true.mp h.2 i
    (List.mem_range.mpr (by rw [← h.1];exact hi)))⟩
theorem triple_len (d : Draw) (j : Nat) :
  (ordinaryTriple d j).length=3∧Short (ordinaryTriple d j):=by
 have h : (List.range 52).all (fun i=>nice 3 (c52List.getD i []))=true:=by decide +kernel
 exact nice_ok (List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.mod_lt _ (by decide))))
theorem last_len (d : Draw) :
  (terminalWord d).length=4∧Short (terminalWord d):=by
 have h : (List.range 78).all (fun i=>nice 4 (c178List.getD i []))=true:=by decide +kernel
 exact nice_ok (List.all_eq_true.mp h _ (List.mem_range.mpr d.terminal.isLt))
theorem fold_lt {xs : List Nat} {n : Nat} (h : xs.length=n∧Short xs) :
    foldDigits xs < 16^n:=h.1 ▸ (fold_spec h.2).1
variable {s : MachineState} {r : Reg}
theorem root_read (h : Data s) (d : Draw) (a : s.getReg r=rootAddr (guard d) d.root.val) :
  Check s .w r (payload d 0):=by
 obtain ⟨ac,eq⟩:=root_entry h (guard d) (by unfold A156.Sampling.guard;omega) d.root
 unfold Check
 rw [a]
 refine ⟨ac,?_⟩
 have b : foldDigits (rootWord (guard d) d.root.val) < 16^6:=fold_lt (root_len d)
 apply BitVec.eq_of_toNat_eq
 rw [LoadKind.read,BitVec.toNat_signExtend,BitVec.msb_eq_decide,BitVec.toNat_setWidth,eq]
 rw [decide_eq_false (by omega : ¬ 2^(32-1) ≤ foldDigits (rootWord (guard d) d.root.val))]
 simp only [Bool.false_eq_true,if_false,Nat.add_zero]
 change _=(word (foldDigits (rootWord (guard d) d.root.val))).toNat
 rw [word_num (by omega)];omega
theorem read_half {w : BitVec 16} {p : Nat} (e : w.toNat=p) :
    w.zeroExtend 64=word p:=by
  subst p
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth,word_num (by omega)];omega
theorem triple_read (h : Data s) (d : Draw) (j : Nat) (hj : j < 12)
  (a : s.getReg r=tripleAddr (d.ordinary.val / 52^j % 52)) :
  Check s .hu r (payload d (j+1)):=by
 obtain ⟨ac,eq⟩:=triple_entry h _ (Nat.mod_lt (d.ordinary.val / 52^j) (by decide))
 unfold Check
 rw [a,payload,strip,if_neg (by omega),if_neg (by omega)]
 exact ⟨ac,read_half eq⟩
theorem last_read (h : Data s) (d : Draw) (a : s.getReg r=lastAddr d.terminal.val) :
  Check s .hu r (payload d 13):=by
 obtain ⟨ac,eq⟩:=last_entry h _ d.terminal.isLt
 unfold Check
 rw [a]
 exact ⟨ac,read_half eq⟩
end A156.VerifyWalk.Ranks
end
section
namespace A156.VerifyWalk.Ranks
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
theorem select_rows {s : MachineState} {f g h w a : Nat} (p : Feed s f g h w a)
    (d : Draw) (gEq : guard d=a)
    (rEq : d.root.val=whichRoot (f%15489377280) (g/19770609664%3))
    (oEq : d.ordinary.val=index f g h)
    (tEq : d.terminal.val=(h%570306048)/7311616) :
    Contract s (payload d):=by
  constructor
  · apply root_read (r:=.x16) ((mark0 s (payload d)).static p.data) d
    rw [pick0,rootAddr,gEq,rEq]
    exact asWord (u31_nat p)
  · apply triple_read (r:=.x15) ((mark1 s (payload d)).static p.data) d 0 (by decide)
    rw [pick1,tripleAddr,oEq,index_match]
    exact asWord (u50_nat p)
  · apply triple_read (r:=.x7) ((mark2 s (payload d)).static p.data) d 1 (by decide)
    rw [pick2,tripleAddr,oEq,index_match]
    exact asWord (u58_nat p)
  · apply triple_read (r:=.x30) ((mark3 s (payload d)).static p.data) d 2 (by decide)
    rw [pick3,tripleAddr,oEq,index_match]
    exact asWord (u69_nat p)
  · apply triple_read (r:=.x15) ((mark4 s (payload d)).static p.data) d 3 (by decide)
    rw [pick4,tripleAddr,oEq,index_match]
    exact asWord (u83_nat p)
  · apply triple_read (r:=.x29) ((mark5 s (payload d)).static p.data) d 4 (by decide)
    rw [pick5,tripleAddr,oEq,index_match]
    exact asWord (u96_nat p)
  · apply triple_read (r:=.x15) ((mark6 s (payload d)).static p.data) d 5 (by decide)
    rw [pick6,tripleAddr,oEq,index_match]
    exact asWord (u109_nat p)
  · apply triple_read (r:=.x17) ((mark7 s (payload d)).static p.data) d 6 (by decide)
    rw [pick7,tripleAddr,oEq,index_match]
    exact asWord (u122_nat p)
  · apply triple_read (r:=.x15) ((mark8 s (payload d)).static p.data) d 7 (by decide)
    rw [pick8,tripleAddr,oEq,index_match]
    exact asWord (u130_nat p)
  · apply triple_read (r:=.x17) ((mark9 s (payload d)).static p.data) d 8 (by decide)
    rw [pick9,tripleAddr,oEq,index_match]
    exact asWord (u152_nat p)
  · apply triple_read (r:=.x11) ((mark10 s (payload d)).static p.data) d 9 (by decide)
    rw [pick10,tripleAddr,oEq,index_match]
    exact asWord (u164_nat p)
  · apply triple_read (r:=.x10) ((mark11 s (payload d)).static p.data) d 10 (by decide)
    rw [pick11,tripleAddr,oEq,index_match]
    exact asWord (u179_nat p)
  · apply triple_read (r:=.x11) ((mark12 s (payload d)).static p.data) d 11 (by decide)
    rw [pick12,tripleAddr,oEq,index_match]
    exact asWord (u188_nat p)
  · apply last_read (r:=.x10) ((mark13 s (payload d)).static p.data) d
    rw [pick13,lastAddr,tEq]
    exact asWord (u195_nat p)
end A156.VerifyWalk.Ranks
end
