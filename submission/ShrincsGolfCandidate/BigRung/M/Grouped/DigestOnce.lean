import ShrincsGolfCandidate.BigRung.M.Grouped.DigestFrame
import ShrincsGolfCandidate.BigRung.GroupedScan
namespace ShrincsGolfCandidate.BigRung.M.Grouped.DigestRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.ShrincsRv
open Ver.Start (Inputs Keep W Run Parsed Blocks)
open DigestFrame (Frame)
open Spec (SigFlat randomizer digestInput Admissible)
open Image (verifyImage)

variable (B : Blocks verifyImage) (H : Hash) {v : Inputs}

structure Ready (B : Blocks verifyImage) (v : Inputs) (r : BitVec 128) (n : Nat) (s : MachineState) : Prop where
  keep : Keep v s
  frame : Frame r v.msg n s
  pc : s.pc = B.hn.entry
  address : s.getReg .x10=256
  len : s.getReg .x11=64
  ret : s.getReg .x31=B.entry+116

theorem first (flat : SigFlat) (hu : Spec.unpack v.sig = some flat) (s : MachineState)
    (pc : s.pc=B.entry+20) (hs : Keep v s) (base : s.getReg .x9=5328) :
    ∃ t, Run H verifyImage s t 39 [] ∧ Ready B v (randomizer flat) (Spec.digestCounter flat) t := by
  obtain ⟨a,sa,pa,ax,ay,az,al,am⟩ := B.counter s pc
  have ka := hs.same am
  rw [base] at ax
  have pos : Lib.GETBITS.pos a=0 := by unfold Lib.GETBITS.pos; rw [ay]; rfl
  have width : Lib.GETBITS.width a=25 := by unfold Lib.GETBITS.width; rw [az]; rfl
  have pre : Lib.GETBITS.Pre a := ⟨by rw [width]; decide, by rw [ax]; decide, by rw [ax,pos]; decide,
    by rw [al]; exact B.even 36 (by decide)⟩
  obtain ⟨g,rg,pg,gp⟩ := Lib.GETBITS.contract B.getbits H a pa pre
  have kg := ka.same (show Ver.Start.Same a g from ⟨gp.regs _ (by decide),gp.mem⟩)
  have gb : Lib.GETBITS.base a=5328 := by rw [gp.addr,pos,ax]; rfl
  have ctr : g.getReg .x10=W (Spec.digestCounter flat) := by
    rw [gp.value,gb,pos,width]; exact congrArg W ((ka.fields hu).digestGETBITS)
  obtain ⟨b,sb,pb,bx,byLen,bl,bsp,bm⟩ := B.mdig g (pg.trans al)
  have start : Run H verifyImage s g 19 [] := (Run.steps sa).cat ⟨_,_,rg,le_rfl,le_rfl⟩
  exact ⟨b,start.cat (.steps sb),kg.frame bsp (Ver.Start.mdig_frame bm),DigestFrame.of_mdig kg hu ctr bm,pb,bx,byLen,bl⟩

theorem once {r : BitVec 128} {n : Nat} {s : MachineState} (ready : Ready B v r n s) : ∃ t,
    Run H verifyImage s t 364 [digestInput r v.msg n] ∧ t.pc=B.entry+120 ∧ Keep v t ∧
    Frame r v.msg n t ∧ t.getReg .x10=(if Admissible (H (digestInput r v.msg n)) then 0 else 1) ∧
    (Admissible (H (digestInput r v.msg n)) → Parsed (H (digestInput r v.msg n)) t) := by
  let q := digestInput r v.msg n
  have hq : Lib.HN.query s=q := ready.frame.query ready.address ready.len
  have pr : Lib.HN.Pre s := ⟨by rw [ready.len]; decide, by rw [ready.len]; decide, by rw [ready.address]; decide,
    by rw [ready.address,ready.len]; decide, by rw [ready.ret]; exact B.even 116 (by decide)⟩
  obtain ⟨u,ru,pu,up⟩ := Lib.HN.contract B.hn H s ready.pc pr
  have count : Lib.HN.blocks s=0 := by unfold Lib.HN.blocks; rw [ready.len]; rfl
  have rh : Run H verifyImage s u 133 [q] := by
    change Rv.Reaches H verifyImage s u 4 (3+130*(Lib.HN.blocks s+1)) [Lib.HN.query s] at ru
    rw [hq,count] at ru; exact ⟨_,_,ru,by decide,by decide⟩
  obtain ⟨e,se,pe,elink,em⟩ := B.gate u (pu.trans ready.ret)
  have ke := (ready.keep.hn up).same em
  have dig : Dig.ADMIT.digest e=H q := by
    rw [← hq]; apply Dig.ADMIT.digest_of_words
    all_goals rw [em.2]; first | exact up.w0 | exact up.w1 | exact up.w2 | exact up.w3
  obtain ⟨t,rt,pt,tp⟩ := Dig.ADMIT.contract B.admitB H e pe
    ⟨ke.sp,ke.loaded,by rw [elink]; exact B.even 120 (by decide)⟩
  have bound : Dig.ADMIT.steps (Dig.ADMIT.digest e) ≤ 230 := by unfold Dig.ADMIT.steps; split_ifs <;> omega
  have endRun : Run H verifyImage e t 230 [] := ⟨_,_,rt,bound,bound⟩
  refine ⟨t,(rh.cat (.steps se)).cat endRun,pt.trans elink,?_,?_,?_,Ver.Start.parsed_of_admit tp dig⟩
  · apply ke.frame (tp.regs _ (by decide)); intro x hx; apply tp.frame
    change ¬(1280 ≤ x.toNat ∧ x.toNat < 1352)
    rcases hx with hx|rfl|rfl <;> first | decide | unfold Ver.Start.Static at hx; omega
  · apply ready.frame.move
    intro a lo hi
    rw [tp.frame _ (by change ¬(1280 ≤ a.toNat ∧ a.toNat < 1352); omega),em.2,
      up.frame _ (by change ¬(200 ≤ a.toNat ∧ a.toNat < 232); omega)]
  · rw [tp.a0,dig]

end ShrincsGolfCandidate.BigRung.M.Grouped.DigestRun
#print axioms ShrincsGolfCandidate.BigRung.M.Grouped.DigestRun.once
