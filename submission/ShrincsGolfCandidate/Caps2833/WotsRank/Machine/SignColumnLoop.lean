import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignRoute0
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LimbFrame
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.PrefixMath
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignLayerPrep
import ShrincsGolfCandidate.Caps2833.WotsRank.Machine.LiveLayer7

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignColumnLoop
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def NextPc (cs : List Nat) : Word := if cs.length=1 then 8780#64 else 8024#64
def Finish (s : MachineState) (buf : Word) (j : Nat) (ds : List Nat) : Prop :=
  ∃ (n c : Nat) (t : MachineState), n≤909*ds.length ∧ c≤939*ds.length ∧ Steps signImage s n c t ∧ t.pc=8796#64 ∧
    (∀ a,FrameOutside alignToDword buf j ds.length a→t.getMem a=s.getMem a) ∧
    (∀ a,FrameOutside id buf j ds.length a→t.getByte a=s.getByte a) ∧
    (∀ i, i<ds.length→t.getByte (byteAt buf (j+i))=BitVec.ofNat 8 (ds.getD i 0)) ∧
    t.getReg .x2=s.getReg .x2 ∧ t.getReg .x3=s.getReg .x3 ∧ t.getReg .x4=s.getReg .x4

theorem run (l len : Nat) (sp buf : Word) (layer : l<8) (size : len≤23) (room : OutputBuffer true sp buf len)
    (cs : List Nat) (j m rank : Nat) (s : MachineState)
    (live : LiveColumns true l j cs) (nonempty : cs≠[]) (length : j+cs.length=len)
    (inside : rank<ways cs m) (small : m<2048) (pc : s.pc=NextPc cs) (h : Start s l j m rank len sp buf) :
    Finish s buf j (unrank 7 cs m rank) := by
  induction cs generalizing j m rank s with
  | nil => exact False.elim (nonempty rfl)
  | cons cap tail ih =>
    obtain ⟨⟨col⟩,rest⟩:=live
    have daddr : SignDigitStore.dest s=byteAt buf j := by unfold SignDigitStore.dest;rw [h.stack,h.target,h.index]
    have bounds : j<len ∧ j<23 := by simp only [List.length_cons] at length;omega
    have s8 : accessValid (s.getReg .x2+8) 8=true := by rw [h.stack];exact (room.stack_at 8 (by decide) (by decide)).1
    have s16 : accessValid (s.getReg .x2+16) 8=true := by rw [h.stack];exact (room.stack_at 16 (by decide) (by decide)).1
    have dst:=room.valid_byte j bounds.1
    cases tail with
    | nil =>
      have jl : j+1=len := length
      have result:=(single_digit m rank cap col.capBound inside).1
      rw [result]
      obtain ⟨t,a,pt,mt,bt,w,rt⟩:=SignLastStore.run s (by simpa [NextPc] using pc) buf j m (by rw [h.stack,h.target])
        (by rw [h.stack,h.length,jl]) h.mass small bounds.2 s8 s16 dst.1
      refine ⟨4,4,t,by change 4≤909;decide,by change 4≤939;decide,a,pt,?_,?_,?_,rt .x2 (by simp [SignColumnRun.frame,SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignLastStore.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]),rt .x3 (by simp [SignColumnRun.frame,SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignLastStore.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]),rt .x4 (by simp [SignColumnRun.frame,SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignLastStore.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])⟩
      · intro k ne;exact mt k (ne j (by omega) (by simp))
      · intro k ne;exact bt k (ne j (by omega) (by simp))
      · intro i hi;simp only [List.length_cons,List.length_nil] at hi
        have ei : i=0 := by omega
        subst i;exact w
    | cons next tail =>
      let remaining:=next::tail
      let d:=SignColumnRun.digit m rank cap remaining
      let r:=SignColumnRun.newRank m rank cap remaining
      have ns : remaining.length>0 := by simp [remaining]
      have jl : j+1+remaining.length=len := by simpa [remaining,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using length
      obtain ⟨n,c,u,bn,bc,a,pu,mu,bu,val,ru,um,ui,ur,good⟩:=SignColumnRun.run s m rank cap l j remaining col
        (by simpa [NextPc] using pc) h.rom layer bounds.2 small h.mass h.rankIn h.linkBase h.index h.dir h.capBase h.base inside s16
        (by rw [daddr];exact dst.1) (by rw [daddr];exact dst.2)
      rw [daddr] at mu bu val
      have st : Start u l (j+1) (m-d) r len sp buf := by
        refine ⟨?_,um,ur,(ru _ (by simp [SignColumnRun.frame,SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignLastStore.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])).trans h.linkBase,ui,(ru _ (by simp [SignColumnRun.frame,SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignLastStore.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])).trans h.dir,(ru _ (by simp [SignColumnRun.frame,SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignLastStore.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])).trans h.capBase,
          (ru _ (by simp [SignColumnRun.frame,SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignLastStore.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])).trans h.base,(ru _ (by simp [SignColumnRun.frame,SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignLastStore.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])).trans h.endIndex,(ru _ (by simp [SignColumnRun.frame,SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignLastStore.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])).trans h.stack,?_,?_⟩
        · intro i hi;rw [bu]
          · exact h.rom i hi
          · intro eq;have z:=congrArg BitVec.toNat eq;rw [addrValue _ _ (by omega)] at z;omega
        · exact (mu _ ((room.stack_at 16 (by decide) (by decide)).2 j bounds.1)).trans h.target
        · exact (mu _ ((room.stack_at 8 (by decide) (by decide)).2 j bounds.1)).trans h.length
      have nextPc : u.pc=NextPc remaining := by
        rw [pu,h.index,h.endIndex,show BitVec.ofNat 64 j+(1:Word)=BitVec.ofNat 64 (j+1) from (BitVec.ofNat_add ..).symm]
        have eq : BitVec.ofNat 64 (j+1)=BitVec.ofNat 64 (len-1) ↔ remaining.length=1 := by
          constructor
          · intro e;have a:=congrArg BitVec.toNat e;change (j+1)%(2^64)=(len-1)%(2^64) at a;omega
          · intro e;have a : j+1=len-1 := by omega
            rw [a]
        simp only [eq,NextPc]
      obtain ⟨p,q,t,bp,bq,b,pt,mt,bt,w,spc,g3,g4⟩:=ih (j+1) (m-d) r u rest (by simp [remaining]) jl good (by omega) nextPc st
      let ds:=unrank 7 remaining (m-d) r
      change Finish s buf j (d::ds)
      refine ⟨n+p,c+q,t,?_,?_,a.trans b,pt,?_,?_,?_,spc.trans (ru _ (by simp [SignColumnRun.frame,SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignLastStore.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])),g3.trans (ru _ (by simp [SignColumnRun.frame,SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignLastStore.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame])),g4.trans (ru _ (by simp [SignColumnRun.frame,SignColumnSearch.frame,SignColumnEnd.frame,SignColumnHead.frame,SignSearchStep.frame,SignSearchEntry.frame,SignSearchBranch.preserved,SignDigitStore.frame,SignRerank.frame,SignLastStore.frame,SignPrefix0.frame,SignPrefix0.reflectFrame,SignRoute0.frame,SignCell0.frame,SignCell0.addressFrame,SignLimbs0Entry.frame,SignPrefix1.frame,SignPrefix1.reflectFrame,SignRoute1.frame,SignCell1.frame,SignCell1.addressFrame,SignLimbs1Entry.frame,SignPrefix2.frame,SignPrefix2.reflectFrame,SignRoute2.frame,SignCell2.frame,SignCell2.addressFrame,SignLimbs2Entry.frame]))⟩
      · change p≤909*ds.length at bp; simp only [List.length_cons];omega
      · change q≤939*ds.length at bq; simp only [List.length_cons];omega
      · intro k ne
        exact (mt k (fun i l u=>ne i (by omega) (by change i<j+1+ds.length at u;change i<j+(ds.length+1);omega))).trans (mu k (ne j (by omega) (by simp)))
      · intro k ne
        exact (bt k (fun i l u=>ne i (by omega) (by change i<j+1+ds.length at u;change i<j+(ds.length+1);omega))).trans (bu k (ne j (by omega) (by simp)))
      · intro i hi
        cases i with
        | zero =>
          simp only [Nat.add_zero,List.getD_cons_zero]
          apply (bt _ _).trans val
          intro k hlo hup
          have dl : ds.length=remaining.length := by
            have cb : ∀c∈remaining, c<2^7 := by
              have general (cs : List Nat) (k : Nat) (hcols : LiveColumns true l k cs) : ∀c∈cs,c<128 := by
                induction cs generalizing k with
                | nil => simp
                | cons cap tail ih =>
                  obtain ⟨⟨col⟩,ht⟩:=hcols
                  intro c z;simp only [List.mem_cons] at z
                  exact z.elim (fun e=>e ▸ col.capBound) (ih (k+1) ht c)
              exact general remaining (j+1) rest
            exact (unrank_valid _ _ _ _ cb good).2.1
          change k<j+1+ds.length at hup
          exact room.byte_ne bounds.1 (by omega) (by omega)
        | succ k =>
          change t.getByte (byteAt buf (j+(k+1)))=BitVec.ofNat 8 (ds.getD k 0)
          rw [show j+(k+1)=j+1+k by omega]
          exact w k (by change k+1<ds.length+1 at hi;change k<ds.length;omega)
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignColumnLoop
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
set_option autoImplicit false
theorem Loaded.stack_preserved {op : Bool} {s t : MachineState} (rom : Loaded op s)
    (sp : Word) (below : sp.toNat+128≤(baseFor op).toNat)
    (mem : ∀ a,(∀ k,k<128→k%8=0→a≠byteAt sp k)→t.getMem a=s.getMem a) : Loaded op t := by
  intro i hi
  let a:=baseFor op+BitVec.ofNat 64 i
  have same : t.getMem (alignToDword a)=s.getMem (alignToDword a) := by
    apply mem
    intro k hk _ eq
    have q:=congrArg BitVec.toNat eq
    have b : (baseFor op).toNat%8=0 ∧ (baseFor op).toNat≤16777216 := by cases op <;> decide
    rw [alignToDword_toNat,show a.toNat=(baseFor op).toNat+i from addrValue _ _ (by omega)] at q
    change _ = (sp+BitVec.ofNat 64 k).toNat at q
    rw [BitVec.toNat_add,BitVec.toNat_ofNat] at q;omega
  change t.getByte a=_
  unfold MachineState.getByte;rw [same];exact rom i hi

theorem stackOffset_ne (sp : Word) (k h : Nat) (ks : k<128) (hs : h<128) (ne : k≠h) :
    byteAt sp k≠byteAt sp h := by
  intro eq;have z:=congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at z;have r:=sp.isLt;omega
#print axioms Loaded.stack_preserved
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignInitialize
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
theorem run (s : MachineState) (p : s.pc = 7764#64) (rom : Loaded true s)
    (l len m count limit : Nat) (sp buf : Word) (layer : l<8) (head : LayerHeader true l len m count limit)
    (small : len≤23) (lower : 2<len) (arg : s.getReg .x10=BitVec.ofNat 64 l)
    (buffer : s.getReg .x13=buf) (stk : s.getReg .x2=sp+128) (area : OutputBuffer true sp buf len)
    (below : sp.toNat+128≤(baseFor true).toNat) :
    ∃ t : MachineState, Steps signImage s 52 61 t ∧ t.pc=8024#64 ∧
      SignColumnLoop.Start t l 0 m (SignSearchBranch.rank s) len sp buf ∧ Saved s t sp ∧
      t.getReg .x3=s.getReg .x3 ∧ t.getReg .x4=s.getReg .x4 ∧
      (∀ a,(∀ k,k<128→k%8=0→a≠byteAt sp k)→t.getMem a=s.getMem a) := by
  let u:=SignSave.save.res.toState s
  obtain ⟨a,pu,spu,ru,saved,bufU,mu⟩:=SignSave.run s sp buf len p stk area
  have romU : Loaded true u:=rom.stack_preserved sp below mu
  obtain ⟨v,b,pv,mv,rv,lenV⟩:=SignLayerLength.run u pu romU l len m count limit layer head ((ru _ (by decide)).trans arg)
  have oldV (r : Reg) (h1 : r≠.x2) (h2 : SignLayerLength.frame r) : v.getReg r=s.getReg r := (rv r h2).trans (ru r h1)
  have spV:=(rv .x2 (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame])).trans spu
  let y:=SignLayerPrep.prep.res.toState v
  obtain ⟨c,py,my,ry,lenY,route,localRoute,ptr,regLen⟩:=SignLayerPrep.run v pv l len sp layer lower small
    ((oldV _ (by decide) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame])).trans arg) lenV spV (area.stack_at 8 (by decide) (by decide)).1
  have romY : Loaded true y := (romU.mem_eq mv).after_stack_word sp below 8 (by decide) my
  obtain ⟨z,d,pz,mz,rz,val,zero⟩:=SignLayerMass.run y py romY l len m count limit layer head ptr
  have before (r : Reg) (h1 : r≠.x2) (h2 : SignLayerLength.frame r) (h3 : SignLayerPrep.frame r) (h4 : SignLayerMass.frame r) :
      z.getReg r=s.getReg r := (rz r h4).trans ((ry r h3).trans (oldV r h1 h2))
  let t:=SignLayerBody.body.res.toState z
  obtain ⟨e,pt,mt,rt,dir,cap,link,stop,base⟩:=SignLayerBody.run z pz l len layer lower small
    ((before _ (by decide) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame]) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame]) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame])).trans arg) ((rz _ (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame])).trans route) ((rz _ (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame])).trans localRoute) ((rz _ (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame])).trans regLen)
  have full (r : Reg) (h1 : r≠.x2) (h2 : SignLayerLength.frame r) (h3 : SignLayerPrep.frame r) (h4 : SignLayerMass.frame r) (h5 : SignLayerBody.frame r) :
      t.getReg r=s.getReg r := (rt r h5).trans (before r h1 h2 h3 h4)
  have fromY (k : Word) : t.getMem k=y.getMem k := (mt k).trans (mz k)
  have fromU (k : Word) (ne : k≠sp+8) : t.getMem k=u.getMem k := (fromY k).trans ((my k ne).trans (mv k))
  have spT : t.getReg .x2=sp := (rt _ (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame])).trans ((rz _ (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame])).trans ((ry _ (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame])).trans spV))
  have valid : SignColumnLoop.Start t l 0 m (SignSearchBranch.rank s) len sp buf := by
    refine ⟨romY.mem_eq fromY,(rt _ (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame])).trans val,?_,link,(rt _ (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame])).trans zero,dir,cap,base,stop,spT,?_,(fromY _).trans lenY⟩
    · unfold SignSearchBranch.rank
      rw [full .x11 (by decide) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame]) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame]) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame]) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame]),full .x12 (by decide) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame]) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame]) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame]) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame])]
    · exact (fromU _ (stackOffset_ne sp 16 8 (by decide) (by decide) (by decide))).trans (bufU.trans buffer)
  refine ⟨t,(((a.trans b).trans c).trans d).trans e,pt,valid,?_,full _ (by decide) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame]) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame]) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame]) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame]),full _ (by decide) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame]) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame]) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame]) (by simp [SignLayerLength.frame,SignLayerPrep.frame,SignLayerMass.frame,SignLayerBody.frame]),?_⟩
  · intro i
    have r:=savedOffset_valid i
    have ne : savedOffset i≠8 := by have hi:=i.isLt;unfold savedOffset;omega
    exact (fromU _ (stackOffset_ne sp _ 8 (by omega) (by decide) ne)).trans (saved i)
  · intro k ne; exact (fromU k (ne 8 (by decide) (by decide))).trans (mu k ne)
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignInitialize
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignUnrank
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.F5_2871.Machine.Base ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem run (s : MachineState) (p : s.pc = 7764#64) (rom : Loaded true s)
    (l m count limit : Nat) (caps : List Nat) (sp buf : Word) (layer : l<8)
    (header : LayerHeader true l caps.length m count limit) (live : LiveColumns true l 0 caps)
    (small : caps.length≤23) (lower : 2<caps.length) (mb : m<2048)
    (arg : s.getReg .x10=BitVec.ofNat 64 l) (buffer : s.getReg .x13=buf) (stk : s.getReg .x2=sp+128)
    (area : OutputBuffer true sp buf caps.length) (below : sp.toNat+128≤(baseFor true).toNat)
    (inside : SignSearchBranch.rank s<ways caps m)
    (link : (s.getReg .x1 &&& ~~~1#64)=s.getReg .x1) :
    let ds:=unrank 7 caps m (SignSearchBranch.rank s)
    ∃ (n c : Nat) (t : MachineState), n≤67+909*caps.length ∧ c≤76+939*caps.length ∧
      Steps signImage s n c t ∧ t.pc=s.getReg .x1 ∧
      (∀ i, i<ds.length→t.getByte (byteAt buf i)=BitVec.ofNat 8 (ds.getD i 0)) ∧
      (∀ a, (∀ k,k<128→k%8=0→a≠byteAt sp k)→FrameOutside alignToDword buf 0 ds.length a→t.getMem a=s.getMem a) ∧
      t.getReg .x2=s.getReg .x2 ∧ t.getReg .x3=s.getReg .x3 ∧ t.getReg .x4=s.getReg .x4 ∧
      (∀ i : Fin 13,t.getReg (savedReg i)=s.getReg (savedReg i)) := by
  let ds:=unrank 7 caps m (SignSearchBranch.rank s)
  have sizeCaps (cs : List Nat) (j : Nat) (arr : LiveColumns true l j cs) : ∀ c∈cs,c<128 := by
    induction cs generalizing j with
    | nil => simp
    | cons cap tail ih =>
      obtain ⟨⟨col⟩,ht⟩:=arr
      intro c z;simp only [List.mem_cons] at z
      exact z.elim (fun e=>e ▸ col.capBound) (ih (j+1) ht c)
  have length : ds.length=caps.length := (unrank_valid 7 caps m _ (sizeCaps caps 0 live) inside).2.1
  obtain ⟨u,a,pu,state,saved,u3,u4,mu⟩:=SignInitialize.run s p rom l caps.length m count limit sp buf layer header small lower arg buffer stk area below
  have nextPc : u.pc=SignColumnLoop.NextPc caps := by rw [SignColumnLoop.NextPc,if_neg (by omega)];exact pu
  obtain ⟨n,c,v,bn,bc,b,pv,mv,bv,values,spv,v3,v4⟩:=SignColumnLoop.run l caps.length sp buf layer small area caps 0 m
    (SignSearchBranch.rank s) u live (by intro eq;rw [eq] at lower;contradiction) (Nat.zero_add _) inside mb nextPc state
  change n≤909*ds.length at bn
  change c≤939*ds.length at bc
  have spill : Saved s v sp := by
    intro i
    have r:=savedOffset_valid i
    apply (mv _ _).trans (saved i)
    intro k _ h
    change k<0+ds.length at h
    apply (area.stack_at _ r.1 r.2).2 k (by omega)
  let t:=SignRestore.restore.res.toState v
  obtain ⟨d,pt,spT,mt,t3,t4,sregs⟩:=SignRestore.run v s sp buf caps.length pv (spv.trans state.stack) area spill link stk.symm
  have byte (k : Word) : t.getByte k=v.getByte k := by
    have hmem : ∀ a,t.getMem a=v.getMem a := mt
    simp only [MachineState.getByte,hmem]
  refine ⟨52+n+15,61+c+15,t,by omega,by omega,(a.trans b).trans d,pt,?_,?_,spT,t3.trans (v3.trans u3),t4.trans (v4.trans u4),sregs⟩
  · intro i hi;rw [byte];simpa only [Nat.zero_add] using values i hi
  · exact fun k noStack noOut=>(mt k).trans ((mv k noOut).trans (mu k noStack))
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignUnrank
end

section
namespace ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignUnrankABI
open RiscvZkvm.Rv64 ShrincsGolf ShrincsGolf.Riscv ShrincsGolfCandidate.F5_2871.Machine.Rv
open ShrincsGolfCandidate.Caps2833.Logical
open ShrincsGolfCandidate.Caps2833.WotsRank.Memory
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem run (s : MachineState) (p : s.pc = 7764#64) (rom : Loaded true s)
    (short : Bool) (k : Fin 4) (sp buf : Word) (rank : Nat)
    (regRank : SignSearchBranch.rank s=rank) (inside : rank<(params short k.val).words)
    (arg : s.getReg .x10=BitVec.ofNat 64 (LayerContract.index short k)) (buffer : s.getReg .x13=buf)
    (stk : s.getReg .x2=sp+128) (area : OutputBuffer true sp buf (params short k.val).len)
    (below : sp.toNat+128≤(baseFor true).toNat) (link : (s.getReg .x1 &&& ~~~1#64)=s.getReg .x1) :
    let z:=params short k.val
    ∃ (n c : Nat) (t : MachineState), n≤67+909*z.len ∧ c≤76+939*z.len ∧ Steps signImage s n c t ∧ t.pc=s.getReg .x1 ∧
      (∀ i, i<z.len→t.getByte (byteAt buf i)=BitVec.ofNat 8 (digits z rank i)) ∧
      (∀ a, (∀ j,j<128→j%8=0→a≠byteAt sp j)→FrameOutside alignToDword buf 0 z.len a→t.getMem a=s.getMem a) ∧
      t.getReg .x2=s.getReg .x2 ∧ t.getReg .x3=s.getReg .x3 ∧ t.getReg .x4=s.getReg .x4 ∧
      (∀ i : Fin 13,t.getReg (savedReg i)=s.getReg (savedReg i)) := by
  let z:=params short k.val
  obtain ⟨header,mapped,count⟩:=LayerContract.metadata true short k
  obtain ⟨layer,size,lower,small,len⟩:=LayerContract.bounds short k
  have actualLen : z.caps.length=z.len := len
  have room : OutputBuffer true sp buf z.caps.length := by rw [actualLen];exact area
  have bounded : SignSearchBranch.rank s<ways z.caps z.weight := by rw [count,regRank];exact inside
  obtain ⟨n,c,t,sn,sc,steps,pc,bytes,mem,r2,r3,r4,saved⟩:=SignUnrank.run s p rom
    (LayerContract.index short k) z.weight z.words (z.words*z.divisor) z.caps sp buf layer header mapped size lower small arg buffer stk room below bounded link
  rw [regRank] at bytes mem
  have dl:=LayerContract.length short k rank inside
  rw [dl] at bytes mem
  rw [actualLen] at sn sc
  refine ⟨n,c,t,sn,sc,steps,pc,?_,mem,r2,r3,r4,saved⟩
  intro i hi
  simpa only [List.getD_eq_getElem?_getD,digits] using bytes i hi
#print axioms run
end ShrincsGolfCandidate.Caps2833.WotsRank.Machine.SignUnrankABI
end
