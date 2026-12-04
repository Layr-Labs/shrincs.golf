import ShrincsGolfCandidate.Bgs4.Machine.WidthTailInputs
import ShrincsGolfCandidate.Bgs4.Machine.WidthTailSweep
import ShrincsGolfCandidate.Bgs4.Machine.WidthTailFit
import ShrincsGolfCandidate.Bgs4.Machine.WidthTailBytes
import ShrincsGolfCandidate.Bgs4.Machine.WidthTailLayout
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthTail
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv Base WidthBits
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

structure CountersAt (s : MachineState) (f a b c d : Nat) : Prop where
  fval : s.getMem 4944=limb f
  aval : s.getMem 4952=limb a
  bval : s.getMem 4960=limb b
  cval : s.getMem 4968=limb c
  dval : s.getMem 4976=limb d

def Fits (bs : List Bool) (f a b c d : Nat) : Prop :=
  lanes bs≤119 ∧ f<2^25 ∧ (CompactColex.bars (WidthCounter.high a b c d)).sum≤12
instance (bs f a b c d) : Decidable (Fits bs f a b c d) := by unfold Fits;infer_instance

theorem finish {img : Image} (loaded : CodeAt img 0x2a30 code) (s : MachineState)
    (entry : s.pc=0x2a30#64) (bs : List Bool) (v f a b c d : Nat)
    (len : bs.length=184) (good : clean bs v) (hf : f<2^26) (ha : a<2^23)
    (hb : b<2^23) (hc : c<2^24) (hd : d<2^24) (ct : CountersAt s f a b c d)
    (flags : ∀ i (hi : i<bs.length), s.getByte (limb (0x2001d+i))≠0 ↔ bs[i]=true)
    (bitmap : ∀ i, i<184 → (s.getByte (limb (3040+i/8))).toNat/2^(i%8)%2=v/2^i%2) :
    ∃ t n m, Steps img s n m t ∧ n≤4200 ∧ m≤4200 ∧
      t.pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64) ∧
      t.getReg .x10=(if Fits bs f a b c d then 0 else 1) ∧
      (∀ addr : Word,addr.toNat<3040 → t.getByte addr=s.getByte addr) ∧
      (Fits bs f a b c d → ∀ j<29,t.getByte (limb (3040+j))=
        (WidthCounter.tail f a b c d ++ BitVec.ofNat 119 (gather bs v)).extractLsb' (8*j) 8) := by
  have obs := observed s bs v len flags bitmap
  obtain ⟨u,n,scan,ns,upc,ptr,acc,ura,um⟩ := gather_run loaded s entry bs v len good obs
  obtain ⟨z,m,ranked,mc,rankedOut⟩ := rank_run loaded u upc
  obtain ⟨zpc,zptr,zlo,zhi,zf,za,zb,zc,zd,zr,ze,zra,zm⟩ := rankedOut
  obtain ⟨t,wrote,endPc,ended,out⟩ := store_run loaded z zpc (zptr.trans ptr)
  have ze' := ze
  simp only [um,ct.fval,ct.aval,ct.bval,ct.cval,ct.dval,acc.count,acc.dirty] at ze'
  have kmax := (lanes_le_length bs).trans_eq len
  have test : z.getReg .x22=0 ↔ Fits bs f a b c d := by
    rw [ze'];exact fits_mask _ _ _ _ _ _ kmax hf ha hb hc hd
  obtain ⟨bytes,preserved⟩ := placed_spec z t _ _ _ _ out
  have aux : ∀ p,z.getMem p=s.getMem p := fun p => (zm p).trans (um p)
  refine ⟨t,n+45+29,n+m+29,(scan.trans ranked).trans wrote,by omega,by omega,?_,?_,?_,?_⟩
  · rw [endPc,zra,ura]
  · exact (ended.trans (status _)).trans (by simp only [test])
  · intro p hp
    rw [preserved p hp]
    unfold MachineState.getByte;rw [aux]
  · intro fit j hj
    have gb : gather bs v<2^119 :=
      (gather_lt bs v).trans_le (Nat.pow_le_pow_right (by decide) fit.1)
    have actual := bytes j hj
    simp only [zlo,zhi,acc.low,acc.high,zf,za,zb,zc,zd,zr,um,ct.fval,ct.aval,ct.bval,ct.cval,ct.dval,
      rank_eq a b c d ha hb hc hd] at actual
    refine actual.trans (congrArg (fun w : BitVec 232 => w.extractLsb' (8*j) 8) ?_)
    exact layout (gather bs v) f a b c d gb fit.2.1
#print axioms finish
end ShrincsGolfCandidate.Bgs4.Machine.WidthTail
