import ShrincsGolfCandidate.Caps2833.Signer.GrindIngress
import ShrincsGolfCandidate.Caps2833.Signer.TreeBlocksG
import ShrincsGolfCandidate.Caps2833.Logical.Digits

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev done (s:MachineState):=b18c8 (b1898 s)
theorem returned (s caller:MachineState) (p:s.pc=0x1898#64) (stk:s.getReg .x2=sp)
    (spills:∀q offset,slot q=some offset → s.getMem (sp+BitVec.ofNat 64 offset)=caller.getReg q):
    Steps signImage s 15 15 (done s) ∧ (done s).pc=(caller.getReg .x1 &&& 0xfffffffffffffffe#64) ∧
    (done s).getReg .x2=0xdffe70#64 ∧
    (∀q offset,slot q=some offset → (done s).getReg q=caller.getReg q) ∧
    (∀a,(done s).getMem a=s.getMem a):=by
  let t:=b1898 s
  have one:=b1898_steps s p (by simp [Result.obligs,b1898Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stk,sp] <;>decide)
  have st:t.getReg .x2=sp:=stk
  have two:=b18c8_steps t rfl (by simp [Result.obligs,b18c8Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,st,sp] <;>decide)
  have base:(done s).getReg .x2=0xdffe70#64:=by change s.getReg .x2+224#64=_;rw [stk];rfl
  have regs(q:Reg)(off:Nat)(saved:slot q=some off):(done s).getReg q=caller.getReg q:=by
    obtain keep:=spills q off saved
    cases q <;> simp [slot] at saved <;>subst off <;>
      first | exact (by change s.getMem (s.getReg .x2+_) = _;rw [stk];exact keep)
  have ra:(done s).pc=(caller.getReg .x1 &&& 0xfffffffffffffffe#64):=by
    change (s.getMem (s.getReg .x2+216#64) &&& 0xfffffffffffffffe#64)=_
    rw [stk,show s.getMem (sp+216#64)=caller.getReg .x1 from spills .x1 216 rfl]
  exact ⟨one.trans two,ra,base,regs,fun _=>rfl⟩
#print axioms returned
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.Stage
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical SignLeaf TreeHash RowsArena
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev missed (p:Logical.Position) (k:Fin 4) (x:Word) := ¬Heap.touches (Heap.firstSlot (route p) k) (params (route p) k.val).height x
def frame (p:Logical.Position) (k:Fin 4) (x:Word):=safe x ∧ untouched x ∧ missed p k x
structure Complete (s t:MachineState) (p:Logical.Position) (k:Fin 4) (ans:TreeResult):Prop where
  pc : t.pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64)
  stack : t.getReg .x2=0xdffe70#64
  regs(q:Reg)(off:Nat)(store:slot q=some off) : t.getReg q=s.getReg q
  raw : rawAt t rootBuffer ans.root
  auth : Heap.material t (Heap.firstSlot (route p) k) ans.auth
  length : ans.auth.length=(params (route p) k.val).height
  bounded (z:Nat) (inside:z∈ans.auth) : z<MerkleSize
  saved : CopyDigit.Captured t (params (route p) k.val) ans.paths
  mem(a:Word)(away:frame p k a) : t.getMem a=s.getMem a

theorem untouchedHigh (x:Word) (hx:0xe00000≤x.toNat):untouched x:=by
  refine ⟨?_,Or.inr (by omega),?_,Or.inr (by omega)⟩
  · right;change 0xdffb30+608≤x.toNat ∧ _;exact ⟨by omega,Or.inr (by change 0xdffdc8+24≤x.toNat;omega)⟩
  · intro j eq;rw [eq] at hx;fin_cases j <;>contradiction

theorem missed_high (p:Logical.Position)(k:Fin 4)(x:Word)(high:0x20000≤x.toNat):missed p k x:=by
  rintro ⟨i,hi,j,rfl⟩
  have room:=(Heap.room (route p) k).1;have num:=j.isLt
  have atSlot:Heap.firstSlot (route p) k+i<38:=by omega
  simp only [Heap.output,←BitVec.ofNat_add,BitVec.toNat_ofNat] at high
  rw [Nat.mod_eq_of_lt (by omega)] at high;omega

theorem spilled (q:Reg) (off:Nat) (atSlot:slot q=some off):
    untouched (sp+BitVec.ofNat 64 off) ∧ 0x20000≤(sp+BitVec.ofNat 64 off).toNat:=by
  cases q <;>simp [slot] at atSlot <;>subst off <;> unfold untouched LeafHash.Outside scratchOutside <;>decide +kernel

theorem end_tree (s t u:MachineState) (sk:SecretKey)(p:Logical.Position)(k:Fin 4)(tape:List Dig)
    (x:List LeafResult × Rows)(a b:ExecCost)
    (input:Input s sk p k)(st:Output s t p k tape a)(grown:Grown t u (route p) k (treeId p k) (.ofNat 64 (leafId p k)) x b):
    ∃n c v,n≤225 ∧ c≤285 ∧ Steps signImage u n c v ∧ Complete s v p k (output p k x):=by
  let r:=route p
  let lf:=leafId p k
  have sw:u.getMem (sp+16#64)=if r then 1#64 else 0#64:=(grown.mem _ (by unfold untouched LeafHash.Outside scratchOutside;decide +kernel)).trans st.routeWord
  have bias(knot:k.val≠3):u.getMem (sp+8#64)=.ofNat 64 (2^height r k.val):=(grown.mem _ (by unfold untouched LeafHash.Outside scratchOutside;decide +kernel)).trans (st.ready.bias knot)
  have ro:rodata u:=by
    intro x h high
    have low:0xe00000≤x.toNat:=by rw [sign_dataBase] at h;omega
    have sg:safe x:=⟨Or.inr (by omega),Or.inr (by omega),Or.inr (by omega)⟩
    exact (grown.mem x (untouchedHigh x low)).trans ((st.frame x sg).trans (input.rom x h high))
  obtain ⟨n,c,w,nle,cle,steps,af⟩:=Heap.auth_run u p k x.2 grown.pc grown.stack grown.layer grown.selected sw bias ro grown.nodes
  have keep(y:Word)(high:0x20000≤y.toNat):w.getMem y=u.getMem y:=af.frame y (missed_high p k y high)
  have spill(q:Reg)(off:Nat)(o:slot q=some off):w.getMem (sp+BitVec.ofNat 64 off)=s.getReg q:=by
    obtain ⟨untouch,high⟩:=spilled q off o
    exact (keep _ high).trans ((grown.mem _ untouch).trans (st.spills _ _ o))
  obtain ⟨ret,back,spout,regs,cells⟩:=returned w s af.pc af.stack spill
  have roots(j:Fin 4):(done w).getMem (rootBuffer+BitVec.ofNat 64 (8*j.val))=u.getMem (rootBuffer+BitVec.ofNat 64 (8*j.val)):=
    (cells _).trans (keep _ (by fin_cases j <;>decide +kernel))
  have raw:rawAt (done w) rootBuffer (x.2 (height r k.val) 0):=by
    obtain ⟨h0,h1,h2,h3⟩:=grown.result
    exact ⟨(by simpa using (roots 0).trans h0),(roots 1).trans h1,(roots 2).trans h2,(roots 3).trans h3⟩
  have inList:lf<x.1.length:=by rw [grown.length];exact selected_lf_lt p k
  have before:=grown.saved lf inList rfl
  change CopyDigit.Captured u (params (leafRoute (route p) k.val (leafId p k)) k.val) x.1[lf].paths at before
  rw [selected_route] at before
  refine ⟨n+15,c+15,_,by omega,by omega,steps.trans ret,back,spout,regs,raw,
    Heap.material_congr _ _ af.values cells,siblings_size _ _ _ _,fun z inside=>sibling_lt _ _ _ _ z inside,?_,?_⟩
  · change CopyDigit.Captured (done w) (params r k.val) ((x.1[lf]?).getD default).paths
    rw [List.getElem?_eq_getElem inList,Option.getD_some]
    apply Private.captured_keep r k _ before
    intro ch d j
    have sc:=Private.region_low (ch:=ch) (n:=70) le_rfl (x:=Chain.location ch d j) ⟨d.val,d.isLt,j,by rw [Nat.zero_add]⟩
    exact (cells _).trans (keep _ (le_trans (by decide) sc.1))
  · intro y h
    exact (cells _).trans ((af.frame _ h.2.2).trans ((grown.mem _ h.2.1).trans (st.frame _ h.1)))

#print axioms end_tree
end ShrincsGolfCandidate.Caps2833.Signer.Stage
end
