import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsFrame
import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyWotsMemory
namespace ShrincsGolfCandidate.Sparse2928.VerifyWotsDecode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3 Rv RvCommon
open _root_.Sparse2928.Digits VerifyWotsDigitStep VerifyWotsBodies VerifyWotsLoops VerifyWotsExit
set_option maxHeartbeats 1200000
set_option maxRecDepth 17000

abbrev Outside (a : Word) : Prop := a.toNat<0xffea88 ∨ 0xffeae8≤a.toNat

structure Done (s t : MachineState) (l : Fin 4) (lo hi : Word) : Prop where
  pc : t.pc=0x219c
  sp : t.getReg .x2=VerifyWotsBlocks.caller
  output : t.getReg .x10=(if wotsAccept l lo hi then 1 else 0)
  saved : Saved s t
  frame : ∀ a : Word,Outside a → t.getMem a=s.getMem a
  result : wotsAccept l lo hi=true → ∀ j:Fin (htL l),
    VerifyDecodeReadback.read32 t.mem (slot j.val)=(W (extractDigit l lo hi j)).truncate 32

private theorem bounds : ∀ l : Fin 4,
    0<htLLo l ∧ 0<htLHi l ∧ htLLo l≤24 ∧ htL l≤24 ∧
    0<htW l ∧ htW l<2^31 ∧ htL l*htW l<2^31 ∧ htTargetSum l < 2^64 := by decide +kernel
private theorem zeroW {n:Nat} (b:n<2^64) : W n=0 ↔ n=0 := by
  constructor
  · intro h;have h':=congrArg BitVec.toNat h;change n%2^64=0 at h';rwa [Nat.mod_eq_of_lt b] at h'
  · intro h;rw [h];rfl

private theorem selfNat (x : Word) : x=W x.toNat := by
  apply BitVec.eq_of_toNat_eq
  exact (Nat.mod_eq_of_lt x.isLt).symm

theorem run (s : MachineState) (l : Fin 4) (lo hi : Word) (pc:s.pc=0x1528)
    (sp:s.getReg .x2=VerifyWotsBlocks.sp) (ly:s.getReg .x17=W l.val) (base:s.getReg .x16=slot 0)
    (ra:s.getReg .x1=0x219c) (data:VerifyDecodeData.Present s)
    (lom:s.getMem 0xffea50=lo) (him:s.getMem 0xffea58=hi) :
    ∃ k c t, Steps Images.verifyImage s k c t ∧ k≤300 ∧ c≤420 ∧ Done s t l lo hi := by
  let u:=(VerifyWotsStart.prog l).toState s
  obtain ⟨first,upc,uz,usum,uj,ul,utab,upos,uf,um,ura,usp⟩:=VerifyWotsStart.run s l pc sp ly base data
  obtain ⟨lp,hp,lb,allb,dpos,dr,space,tar⟩:=bounds l
  let d:=htW l
  let left:=htLLo l
  let right:=htLHi l
  let ls:Fin 25:=⟨left,by omega⟩
  let ends:Fin 25:=⟨htL l,by omega⟩
  have lroom : 0+left*d<2^31 := by
    have h:htLLo l ≤ htL l := by unfold htL;omega
    exact Nat.zero_add _ ▸ (Nat.mul_le_mul_right d h).trans_lt space
  have xlo : u.getReg .x15=W lo.toNat := uz.trans (lom.trans (selfNat lo))
  obtain ⟨v,vpath,vpc,vpos,vfix,vz,vsum,vm,_,vr⟩:=decode false left u 0 ls d lo.toNat 0 upc upos uf xlo usum
    dpos dr lo.isLt lroom (Nat.zero_add _) lp
  let ds:=digits d lo.toNat left
  have vm' : v.mem=writeDigits s.mem 0 ds := by change u.mem=s.mem at um;rw [vm,um]
  have xL:v.getReg .x12=W (htL l):=(vr .x12 (by simp [keeps])).trans ul
  have xJ:v.getReg .x13=W left := (vr .x13 (by simp [keeps])).trans uj
  have xa:v.getReg .x14=VerifyWotsStart.entryA l := (vr .x14 (by simp [keeps])).trans utab
  have xsp:v.getReg .x2=VerifyWotsBlocks.sp := (vr .x2 (by simp [keeps])).trans usp
  have xra:v.getReg .x1=0x219c := (vr .x1 (by simp [keeps])).trans (ura.trans ra)
  have lsize:ds.length=left := VerifyWotsMath.list_len _ _ _
  have vframe (a:Word) (h:Outside a) : v.getMem a=s.getMem a := by
    change v.mem a=s.mem a
    rw [vm']; exact VerifyWotsMemory.frame s.mem 0 ds (by omega) a h
  have tout:Outside (VerifyWotsStart.entryB l) := (by decide +kernel : ∀ i:Fin 4,Outside (VerifyWotsStart.entryB i)) l
  have rd:v.getMem (VerifyWotsStart.entryB l)=VerifyWotsStart.radixWord l :=
    (vframe _ tout).trans (VerifyWotsStart.table s l data).2
  let b:=(VerifyWotsHighStart.test l).toState v
  obtain ⟨ck,bpc,bt,bm,br⟩:=VerifyWotsHighStart.checkLow v l vpc xa rd
  have join:=first.trans (vpath.trans ck)
  have saved := VerifyWotsFrame.trans (VerifyWotsFrame.lo s l)
    (VerifyWotsFrame.trans (VerifyWotsFrame.loop vr) (VerifyWotsFrame.check br))
  have rra:b.getReg .x1=0x219c := (br .x1 (by decide)).trans xra
  have rsp:b.getReg .x2=VerifyWotsBlocks.sp := (br .x2 (by decide)).trans xsp
  have frame (a:Word) (h:Outside a) : b.getMem a=s.getMem a :=
    (congrFun bm a).trans (vframe a h)
  have lpow:0<d^left:=Nat.pow_pos dpos
  have lquot : lo.toNat/d^left <2^64 := (Nat.div_le_self _ _).trans_lt lo.isLt
  have cond : v.getReg .x15=0 ↔ lo.toNat<htLimLo l := by
    rw [vz,zeroW lquot];exact Nat.div_eq_zero_iff_lt lpow
  have sizes : 39+8*left+2+7 ≤ 300 ∧ 39+14*left+2+7≤420 ∧
        39+8*left+2+26+11*right+7≤300 ∧ 39+14*left+2+26+17*right+7≤420 := by
    exact (by decide +kernel : ∀ i:Fin 4,39+8*htLLo i+2+7≤300 ∧ 39+14*htLLo i+2+7≤420 ∧
      39+8*htLLo i+2+26+11*htLHi i+7≤300 ∧ 39+14*htLLo i+2+26+17*htLHi i+7≤420) l
  by_cases good:lo.toNat<htLimLo l
  · rw [if_pos (cond.mpr good)] at bpc
    let h:=(VerifyWotsHighStart.highProg l).toState b
    obtain ⟨hp0,hpc,hz,hsum,htgt,hpos,hfix,hm,hra,hsp⟩:=VerifyWotsHighStart.run b l bpc rsp
      ((br .x12 (by decide)).trans xL) ((br .x13 (by decide)).trans xJ)
      ((br .x16 (by decide)).trans vfix.base) ((br .x10 (by decide)).trans vfix.radix)
    have hiw : h.getReg .x15=W hi.toNat := hz.trans ((frame _ (by unfold Outside;decide)).trans (him.trans (selfNat hi)))
    have hsw : h.getReg .x11=W ds.sum := hsum.trans ((br .x11 (by decide)).trans (by simpa using vsum))
    have dsbd:ds.sum≤left*d := VerifyWotsMath.list_sum _ _ _ dpos
    have highRoom : ds.sum+right*d<2^31 := by
      have all:left*d+right*d<2^31 := by rw [← Nat.add_mul];exact space
      omega
    obtain ⟨t,tr,tpc,tpos,tf,tz,ts,tm,dup,trg⟩:=decode true right h left ends d hi.toNat ds.sum hpc hpos hfix hiw hsw
      dpos dr hi.isLt highRoom rfl hp
    let ds2:=digits d hi.toNat right
    have rz:t.getReg .x17=W (hi.toNat/d^right) := (dup rfl).trans tz
    have sigsum:ds.sum+ds2.sum=digitSum l lo hi := VerifyWotsMath.correct_sum _ _ _
    have mt : t.mem=writeDigits s.mem 0 (List.ofFn (extractDigit l lo hi)) := by
      rw [tm,hm,bm,vm',← VerifyWotsMath.layout,VerifyWotsMath.mem_append,lsize,Nat.zero_add]
    have ds2bd := VerifyWotsMath.list_sum d hi.toNat right dpos
    have sumfit:digitSum l lo hi<2^64 := by have :ds2.sum≤right*d:=ds2bd;omega
    have rzfit : hi.toNat/d^right<2^64 := (Nat.div_le_self _ _).trans_lt hi.isLt
    let finish:=VerifyWotsExit.finish.res.toState t
    obtain ⟨endRun,ep,esp,out,em,er⟩:=high_run t tpc
      ((trg .x1 (by simp [keeps])).trans (hra.trans rra)) ((trg .x2 (by simp [keeps])).trans hsp)
      (hi.toNat/d^right) (digitSum l lo hi) (htTargetSum l) rz (ts.trans (congrArg W sigsum))
      ((trg .x14 (by simp [keeps])).trans (htgt.trans bt)) rzfit sumfit tar
    have eq : (hi.toNat/d^right=0 ∧ digitSum l lo hi=htTargetSum l) ↔ wotsAccept l lo hi=true := by
      simp [wotsAccept,good,decide_eq_true_eq,Nat.div_eq_zero_iff_lt (Nat.pow_pos dpos),htLimHi,d,right]
      intro _;exact decide_eq_true_iff.symm
    have wmem : finish.mem=writeDigits s.mem 0 (List.ofFn (extractDigit l lo hi)):=em.trans mt
    refine ⟨_,_,_,((join.trans hp0).trans tr).trans endRun,?_,?_,⟨ep,esp,?_,?_,?_,?_⟩⟩
    · dsimp [kStep];omega
    · dsimp [cStep];omega
    · simpa only [eq] using out
    · exact VerifyWotsFrame.trans saved (VerifyWotsFrame.trans (VerifyWotsFrame.hi b l)
        (VerifyWotsFrame.trans (VerifyWotsFrame.loop trg) er))
    · intro a ha;change finish.mem a=s.mem a;rw [wmem]
      exact VerifyWotsMemory.frame s.mem 0 _ (by simpa using allb) a ha
    · intro _ j;rw [wmem]
      let i:Fin (List.ofFn (extractDigit l lo hi)).length := ⟨j.val,by simp [j.isLt]⟩
      have rd':=VerifyWotsMemory.read s.mem 0 _ i (by simpa using allb)
      simpa [i] using rd'
  · rw [if_neg (fun z => good (cond.mp z))] at bpc
    obtain ⟨endRun,ep,esp,out,em,er⟩:=reject_run b bpc rra rsp
    have neg:wotsAccept l lo hi=false := by simp [wotsAccept,good]
    refine ⟨_,_,_,join.trans endRun,?_,?_,⟨ep,esp,by simpa [neg] using out,VerifyWotsFrame.trans saved er,
      fun a ha => (congrFun em a).trans (frame a ha),by simp [neg]⟩⟩
    · dsimp [kStep];omega
    · dsimp [cStep];omega

end ShrincsGolfCandidate.Sparse2928.VerifyWotsDecode
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyWotsDecode.run
