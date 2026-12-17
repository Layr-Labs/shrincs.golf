-- PiHiker, 2026-12-16. Share both loop bodies across the 22 top chains.
import ShrincsGolfCandidate.Match.Machine.FoldCalls

/-! # Direct calls for the single key-generation layer

All chains of the last layer use width 43. After setting the chain number
and optional table offset, call the appropriate header. Both headers fall
through to the corresponding constant-size walk, which returns via x4.
The stores that follow a call are the original chain-dependent stores.
-/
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


namespace Trace.Compact

open SFit (activeBase activeCount bitmap cacheEnd points)
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
variable {image : Image} {base : Word} {l : Fin 4} {c tree lf src dst i j n : Nat}
    {s t u : MachineState} {x : S54F.Sends} {v : S54F.Table}


namespace KLeaf

def core (_l : Fin 4) : Word := 0x1708
def label (p : Bool) : Word := if p then 0x160c else 0x1684
def plainTarget (l : Fin 4) (c : Nat) : Word := if plainAt l c then 0x1638 else 0x16ac
def head (p : Bool) : Header := if p then .p42 else .a42
def body (p : Bool) : List (BitVec 32) :=
  (head p).arith ++ (fetchStart ++ (loopCode p ++ ret))
def prologue : List (BitVec 32) :=
  [goWord 0x1608 (core 3)] ++ (body true ++ body false)

theorem prologue_length : prologue.length = 64 := by decide +kernel

structure Sites (im : Image) : Prop where
  header : ∀ p : Bool, CodeAt im (label p) ((head p).arith ++ fetchStart)
  ordinaryBody : ∀ p : Bool, CodeAt im (if p then 0x1638 else 0x16ac) (loopCode p ++ ret)

theorem start (hc : CodeAt image 0x1608 prologue) (pc : s.pc = 0x1608) :
    Steps image s 1 1 (s.setPC (core 3)) ∧ Sites image := by
  obtain ⟨goAt,b⟩ := split_code hc
  obtain ⟨p,a⟩ := split_code b
  have acode : CodeAt image (label false)
      ((head false).arith ++ (fetchStart ++ (loopCode false ++ ret))) := a
  unfold body at p
  rw [← List.append_assoc] at p acode
  obtain ⟨ph,pt⟩ := split_code p
  obtain ⟨ah,atBody⟩ := split_code acode
  refine ⟨jump_run (a := 0x1608) (b := core 3) (by decide +kernel) goAt pc,?_,?_⟩
  · intro x; cases x
    · exact ah
    · exact ph
  · intro x; cases x
    · exact atBody
    · exact pt

def site (l : Fin 4) (c : Nat) := core l + W (4 * skip l c) + W (4*countOps l c)
def delta (l : Fin 4) (c : Nat) := (label (plainAt l c) - site l c).toNat % 2^21

def callWord (l : Fin 4) (c : Nat) := jump 4 (delta l c)
def chainCode (l : Fin 4) (c : Nat) := operands l c ++ ([callWord l c] ++ endCode (row91 l) c)
def prefixCode (l : Fin 4) : Nat → List (BitVec 32)
  | 0 => []
  | c+1 => prefixCode l c ++ chainCode l c
def leafCode (l : Fin 4) := prefixCode l (row91 l).size

theorem length_eq (l : Fin 4) (c : Nat) : (prefixCode l c).length = skip l c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [prefixCode,chainCode,List.length_append,ih,skip,ops_len,List.length_cons,List.length_nil]
    omega

theorem site_eq (l : Fin 4) (c : Nat) :
    next (next (core l) (prefixCode l c)) (operands l c) = site l c := by
  rw [next,next,length_eq,ops_len]; rfl

def CallOK (l : Fin 4) (c : Nat) : Prop :=
  isCall (callWord l c) (BitVec.ofNat 21 (delta l c)) = true ∧
  site l c + signExtend21 (BitVec.ofNat 21 (delta l c)) = label (plainAt l c) ∧
  (site l c + 4#64) &&& ~~~1#64 = site l c + 4#64
instance (l : Fin 4) (c : Nat) : Decidable (CallOK l c) := by unfold CallOK; infer_instance

theorem checked (l : Fin 4) (c : Nat) (hc : c < (row91 l).size) : CallOK l c := by
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  have all : ∀ (a : Fin 4) (b : Fin 22), CallOK a b.val := by decide +kernel
  exact all l ⟨c,cl⟩


def code := prologue ++ leafCode 3

theorem leaf_length : (leafCode 3).length = 156 := by
  rw [leafCode,length_eq]; decide +kernel

theorem code_length : code.length = 220 := by
  rw [code,List.length_append,prologue_length,leaf_length]

theorem cost_shape (l : Fin 4) (hl : l = 3) (c : Nat) (hc : c < (row91 l).size) :
    (row91 l).top c = 42 := by
  subst l
  have all : ∀ i : Fin 22, (row91 3).top i.val = 42 := by decide +kernel
  exact all ⟨c,hc⟩

variable {tab : Nat}

theorem drive {pc0 : Word} (sp : Space src dst) (hi : lf < 1024)
    (hc : c < (row91 l).size) (md : l = 3) (links : Sites image)
    (origin : next base (operands l c) = site l c)
    (code : CodeAt image base (operands l c))
    (call : CodeAt image (next base (operands l c)) [callWord l c])
    (pc : s.pc = base)
    (g : GenAtBase tab l tree lf src dst x c v s)
    (dest : pc0 = plainTarget l c) :
    ∃ t, Steps image s 13 13 t ∧
      WalkAtBase tab pc0 l lf c 0 ((row91 l).top c) (x c) t ∧
      RegsPreserved walkRegs (s.setReg .x4 (site l c + 4#64)) t ∧
      ∀ a, t.getMem a = s.getMem a := by
  have cl : c < 22 := by have := (row91 l).shape.1; unfold S54F.Row.size at hc; omega
  have nz : (row91 l).top c ≠ 0 := by
    have := (row91 l).shape.2.2.1
    unfold S54F.Row.top S54F.Row.width; split <;> omega
  obtain ⟨a,sa,pa,ac,ap,ra,ma⟩ := ops_run hc code pc g.x23
  obtain ⟨dec,toPc,_⟩ := checked l c hc
  have link := go ((CodeAt.fetch_at call 0 (callWord l c) rfl a (by simpa using pa)).trans (isCall_eq _ _ dec))
  let d := head (plainAt l c)
  let b := (a.setReg .x4 (site l c+4)).setPC (label (plainAt l c))
  have ab : Steps image a 1 1 b := by
    rw [pa,origin,toPc] at link
    exact link
  have rb : RegsPreserved walkRegs (s.setReg .x4 (site l c+4)) b := by
    intro r hr
    have e := ra.mono (show ∀ i ∈ ([.x13,.x17] : List Reg), i ∈ walkRegs by decide) r hr
    cases r <;> first | rfl | exact e
  have mb (p) : b.getMem p = s.getMem p := ma p
  obtain ⟨arith,headCode⟩ := split_code (links.header (plainAt l c))
  obtain ⟨f,bf,pf,ptr,cnt,plain,rf,mf⟩ := calc_run d cl arith (show b.pc = (label (plainAt l c)) from rfl)
    ac ((ra _ (by decide)).trans g.x21) ((ra _ (by decide)).trans g.x26)
  have data : NodeAt f (W (src+24*c)) (x c) := by
    simp only [NodeAt,mf,mb]; exact g.inputs c hc
  obtain ⟨u,fu,pu,nd,word,ru,mu⟩ := load_run headCode pf sp cl ptr data
    ((rf _ (by decide)).trans ac)
  have reg : RegsPreserved walkRegs (s.setReg .x4 (site l c + 4#64)) u :=
    (rb.trans (c := walkRegs) rf (fun _ h => h) (by decide)).trans ru (fun _ h => h) (by decide)
  have kind : d.plain = plainAt l c := by unfold d head; cases plainAt l c <;> rfl
  have run := ((sa.trans ab).trans bf).trans fu
  have num : countOps l c + 1 + d.arith.length + 5 = 13 := by
    unfold d countOps head; cases plainAt l c <;> rfl
  rw [num] at run
  refine ⟨_,run,⟨?_,nd,(reg .x5 (by decide)).trans g.x5,(reg .x11 (by decide)).trans g.x11,
    (reg .x12 (by decide)).trans g.x12,?_,?_,(reg .x25 (by decide)).trans g.x25,
    (reg .x27 (by decide)).trans g.x27,?_⟩,reg,fun a => (mu a).trans ((mf a).trans (mb a))⟩
  · rw [loopPC,if_neg nz,dest,pu]
    unfold plainTarget head label
    cases plainAt l c <;> rfl
  · have hdr := packHdr0_fHt l lf c (by omega) (by omega) (by omega)
    rw [BitVec.or_comm] at hdr
    change u.getReg .x13 = _
    rw [word,rf .x24 (by decide),show b.getReg .x24 = s.getReg .x24 from ra .x24 (by decide),g.x24]
    exact hdr
  · change u.getReg .x16 = _
    rw [ru _ (by decide),cnt,cost_shape l md c hc]
    unfold d head; cases plainAt l c <;> rfl
  · split
    next h =>
      exact (ru _ (by decide)).trans (plain (kind.trans (decide_eq_true h)))
    next h =>
      change u.getReg .x17 = _
      rw [ru _ (by decide),rf _ (by decide)]
      exact ap (decide_eq_false h)

def plainFee (l : Fin 4) (c : Nat) := (charge l c).add ⟨6,6,0,0⟩
def plainPrice (l : Fin 4) (c : Nat) := (total l c).add ⟨6*c,6*c,0,0⟩

theorem plainPrice_succ (l : Fin 4) (c : Nat) :
    plainPrice l (c+1) = (plainPrice l c).add (plainFee l c) := by
  simp only [plainPrice,plainFee,total,ExecCost.add,ExecCost.mk.injEq]; omega

theorem ordinary_piece (valid : Site tab l) (space : Space src dst)
    (hlo : lf < 1024) (hc : c < (row91 l).size)
    (bankAt : Sites image) (atBase : base = next (core l) (prefixCode l c))
    (low : l = 3)
    (link : CodeAt image base (chainCode l c)) (pc : s.pc = base)
    (h : GenAtBase tab l tree lf src dst x c v s) :
    SimRun image s ((row91 l).walkM (address tree lf) v c ((row91 l).top c)
      ((row91 l).start (row91 l).top c) (x c)) (plainFee l c).steps fun t w k =>
      t.pc = next base (chainCode l c) ∧ GenAtBase tab l tree lf src dst x (c+1) (Function.update v c w) t ∧
      RegsPreserved clob s t ∧ MemEqOutside (genRange dst) s t ∧ k = plainFee l c := by
  obtain ⟨start,tail⟩ := split_code link
  obtain ⟨call,finish⟩ := split_code tail
  obtain ⟨body,back⟩ := split_code (bankAt.ordinaryBody (plainAt l c))
  have pos : next base (operands l c) = site l c := by rw [atBase,site_eq]
  obtain ⟨u,run,wu,ru,mu⟩ := drive space hlo hc low bankAt pos
    start call pc h (show plainTarget l c = _ from rfl)
  let a := s.setReg .x4 (site l c+4)
  have fr : WalkFrame l c a u := ⟨ru,fun j _ => mu j⟩
  have ga := linkedGen (site l c+4) h
  have walk := run_chain_base l c valid body (tree := tree) hlo hc ((row91 l).top c) 0 (Nat.zero_add _)
    (ga.bufs.keep valid fr) wu
  rw [S54F.Row.start,Nat.sub_self]
  have steps : (plainFee l c).steps = 13+stepsPer (plainAt l c)*(row91 l).top c+
      (1+(endCode (row91 l) c).length) := by simp only [plainFee,charge,ExecCost.add]; omega
  rw [steps]
  refine (SimRun.steps_then run walk).then_steps_var (M := 1+(endCode (row91 l) c).length) ?_
  rintro y w _ ⟨_,⟨py,node,fy,rfl⟩,_,rfl⟩ _
  have f := fr.trans fy
  let pc' := next (next base (operands l c)) [callWord l c]
  have rb : Steps image y 1 1 (y.setPC pc') := by
    have retpc : y.getReg .x4 &&& ~~~1#64 = pc' := by
      rw [f.1 .x4 (by decide)]
      unfold pc'
      rw [pos]
      exact (checked l c hc).2.2
    have py' : y.pc = next (plainTarget l c) (loopCode (plainAt l c)) := by
      rw [py]; unfold plainTarget; cases plainAt l c <;> rfl
    exact retpc ▸ return_step back py'
  have nd : NodeRegs (y.setPC pc') .x28 .x29 .x30 (w ((row91 l).top c)) := by
    simpa [NodeRegs] using node
  obtain ⟨t,st,pt,rg,out⟩ := end_run space hc finish (show (y.setPC pc').pc = pc' from rfl)
    ((f.1 .x9 (by decide)).trans ga.x9) ((f.1 .x22 (by decide)).trans ga.x22) nd
  have f' : WalkFrame l c a (y.setPC pc') := ⟨f.1,fun i h => f.2 i h⟩
  refine ⟨_,_,_,le_rfl,rb.trans st,?_,ga.advance valid space hc f' rg out,?_,?_,?_⟩
  · rw [chainCode,next_append,next_append]; exact pt
  · exact (linkedMode s (site l c + 4)).trans
      (f'.1.trans (c := walkRegs) rg (fun _ z => z) (fun _ z => z)) (by decide) (by decide)
  · exact (f'.mem.mono (fun _ ha r hr => ha r (List.mem_cons_of_mem _ hr))).trans
      (Saved.frame space out hc).1
  · simp only [plainFee,charge,ExecCost.add,ExecCost.mk.injEq]; omega

theorem ordinary_prefix (valid : Site tab l) (space : Space src dst) (hlo : lf < 1024)
    (sites : Sites image) (origin : base = core l) (low : l = 3)
    (pc : s.pc = base) (h : GenAtBase tab l tree lf src dst x 0 (fun _ _ => 0) s)
    (c : Nat) (hc : c ≤ (row91 l).size) (link : CodeAt image base (prefixCode l c)) :
    SimRun image s ((row91 l).runM (address tree lf) (row91 l).top x c) (plainPrice l c).steps
      fun t v k => t.pc = next base (prefixCode l c) ∧ GenAtBase tab l tree lf src dst x c v t ∧
        RegsPreserved clob s t ∧ MemEqOutside (genRange dst) s t ∧ k = plainPrice l c := by
  induction c with
  | zero =>
    rw [S54F.Row.runM,show plainPrice l 0 = ⟨0,0,0,0⟩ from rfl]
    refine (SimRun.of_steps_val (fun _ _ : Nat => (0 : Node)) (Steps.refl s)).conseq le_rfl ?_
    rintro u a k ⟨rfl,rfl,rfl⟩ _
    exact ⟨by simpa [next,prefixCode],h,RegsPreserved.refl _ _,MemEqOutside.refl _ _,rfl⟩
  | succ c ih =>
    rw [prefixCode] at link
    obtain ⟨pre,last⟩ := split_code link
    rw [S54F.Row.runM,prefixCode,next_append,plainPrice_succ]
    refine ((ih (by omega) pre).bind (fun t v _ ht _ =>
      simMapBind (ordinary_piece valid space hlo hc sites (by rw [origin]) low last ht.1 ht.2.1) (fun w => Function.update v c w))).conseq le_rfl ?_
    rintro u _ k ⟨t,v,k1,k2,⟨_,_,r1,m1,rfl⟩,_,⟨w,⟨p,h',r2,m2,rfl⟩,rfl⟩,_,rfl⟩ _
    exact ⟨p,h',r1.trans r2 (fun _ z => z) (fun _ z => z),m1.trans m2,rfl⟩

/-- Entire generation body, from the first start load through the last
root store. Only the two scratch regions and the 72-byte output may change. -/
theorem ordinary_leaf (valid : Site tab l) {co : List Nat} (space : Space src dst) (hlo : lf < 1024)
    (sites : Sites image) (origin : base = core l) (low : l = 3)
    (link : CodeAt image base (leafCode l)) (pc : s.pc = base)
    (h : GenAtBase tab l tree lf src dst (startOf l co lf) 0 (fun _ _ => 0) s) :
    SimRun image s (htLeafM l tree lf co false) (plainPrice l (row91 l).size).steps fun t y k =>
      t.pc = next base (leafCode l) ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase tab l tree 0 (fun _ _ => 0) t ∧ RegsPreserved clob s t ∧
      MemEqOutside (genRange dst) s t ∧ k = plainPrice l (row91 l).size := by
  rw [generate_eq]
  refine (simMapBind (ordinary_prefix valid space hlo sites origin low pc h _ le_rfl link) _).conseq le_rfl ?_
  rintro t y k ⟨v,⟨p,g,r,m,e⟩,rfl⟩ _
  refine ⟨p,rfl,rfl,?_,g.restart,r,m,e⟩
  intro i hi
  have endAt := g.outs i (by unfold S54F.Row.size; omega)
  interval_cases i <;> exact endAt


theorem run {tree lf src dst : Nat} {co : List Nat}
    (space : Space src dst) (hlo : lf < 1024)
    (link : CodeAt image 0x1608 code) (pc : s.pc = 0x1608)
    (h : GenAtBase 0xfff9f0 3 tree lf src dst (startOf 3 co lf) 0 (fun _ _ => 0) s) :
    SimRun image s (htLeafM 3 tree lf co false) (1+(plainPrice 3 (row91 3).size).steps) fun t y k =>
      t.pc = 0x1978 ∧ y.1.length = 3 ∧ y.2 = [] ∧
      (∀ i < 3, NodeAt t (BitVec.ofNat 64 (dst+24*i)) (y.1.getD i 0)) ∧
      BuffersBase 0xfff9f0 3 tree 0 (fun _ _ => 0) t ∧ RegsPreserved clob s t ∧
      MemEqOutside (genRange dst) s t ∧ k = (ExecCost.mk 1 1 0 0).add (plainPrice 3 (row91 3).size) := by
  obtain ⟨headCode,leaf⟩ := split_code link
  obtain ⟨skip,links⟩ := start headCode pc
  have after : CodeAt image (core 3) (leafCode 3) := leaf
  have g : GenAtBase 0xfff9f0 3 tree lf src dst (startOf 3 co lf) 0 (fun _ _ => 0) (s.setPC (core 3)) := by
    refine ⟨h.inputs,⟨h.bufs.ro,h.bufs.treeWord,h.bufs.zeros,?_⟩,h.zeros,h.outs,h.x5,h.x9,
      h.x11,h.x12,h.x21,h.x22,h.x23,h.x24,h.x25,h.x26,h.x27⟩
    intro j hj
    have z := h.bufs.pairs j hj
    exact ⟨z.treeWord,z.fst,z.snd,z.bits⟩
  have go := ordinary_leaf (l := 3) (co := co) (by unfold Site; decide) space hlo links
    rfl rfl after (show (s.setPC (core 3)).pc = core 3 from rfl) g
  refine (SimRun.steps_then skip go).conseq le_rfl ?_
  rintro t y k ⟨c,⟨p,len,emp,out,buf,reg,mem,rfl⟩,_,rfl⟩ _
  have pe : next (core 3) (leafCode 3) = 0x1978 := by rw [next,leaf_length]; rfl
  exact ⟨p.trans pe,len,emp,out,buf,reg,mem,rfl⟩

end KLeaf
end Trace.Compact
end Survive.Fold91
end ShrincsGolfCandidate.S2769.Machine
