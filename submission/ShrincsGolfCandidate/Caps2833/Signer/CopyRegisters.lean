import ShrincsGolfCandidate.Caps2833.Signer.CopyHead
import ShrincsGolfCandidate.Caps2833.Signer.CapturePath
import ShrincsGolfCandidate.Caps2833.Signer.Grind
import ShrincsGolfCandidate.Caps2833.Signer.CaptureDigit
import ShrincsGolfCandidate.Caps2833.Signer.SignLeafLeafReturn
import ShrincsGolfCandidate.Caps2833.Signer.CaptureFront
import ShrincsGolfCandidate.Caps2833.Signer.RowWitness
import ShrincsGolfCandidate.Caps2833.Signer.AuthBase
import ShrincsGolfCandidate.Caps2833.Verify.DigitStore
import ShrincsGolfCandidate.Caps2833.Signer.LeafSite
import ShrincsGolfCandidate.Caps2833.Signer.DigestProtected

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def temps : List Reg := [.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17]

theorem iter_regs (s:MachineState) (n:Nat) : RegsPreserved temps s (iter s n) :=by
  induction n generalizing s with
  | zero=>exact RegsPreserved.refl _ _
  | succ n ih=>
    intro r nr
    have load : (b1d44 s).getReg r=s.getReg r:=
      (setPC_regsPreserved temps _ _ r nr).trans (setReg_regsPreserved (clob:=temps) (rd:=.x14) (by decide) s _ r nr)
    have copy(u:MachineState) : (b1d48 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1d48Sym.res.st) (by decide +kernel) u _ r nr
    have tail(u:MachineState) : (b1d78 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1d78Sym.res.st) (by decide +kernel) u _ r nr
    exact (ih (copied s) r nr).trans ((tail _).trans ((copy _).trans load))

theorem start_regs (s:MachineState) : RegsPreserved temps s (initialized s) :=by
  intro r nr
  have a(u:MachineState) : (b1d00 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1d00Sym.res.st) (by decide +kernel) u _ r nr
  have b(u:MachineState) : (b1d14 u).getReg r=u.getReg r:=
    (setPC_regsPreserved temps _ _ r nr).trans (setReg_regsPreserved (clob:=temps) (rd:=.x12) (by decide) u _ r nr)
  have c(u:MachineState) : (b1d18 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1d18Sym.res.st) (by decide +kernel) u _ r nr
  have d(u:MachineState) : (b1d20 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1d20Sym.res.st) (by decide +kernel) u _ r nr
  have e(u:MachineState) : (b1d34 u).getReg r=u.getReg r:=
    (setPC_regsPreserved temps _ _ r nr).trans (setReg_regsPreserved (clob:=temps) (rd:=.x10) (by decide) u _ r nr)
  have f(u:MachineState) : (b1d38 u).getReg r=u.getReg r:=SymState.regsPreserved (st:=b1d38Sym.res.st) (by decide +kernel) u _ r nr
  exact (f _).trans ((e _).trans ((d _).trans ((c _).trans ((b _).trans (a _)))))

#check iter_regs
#check start_regs
end ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical SignLeaf.Chain Verify.ChainModel
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem stored_get (s:MachineState) (ch d:Nat) (xs:List Nat) (saved:stored s ch d xs) (i:Nat) (hi:i<xs.length) :
    atNode s ch (d+i)=nodeOf xs[i] :=by
  induction xs generalizing d i with
  | nil=>simp at hi
  | cons x xs ih=>
    cases i with
    | zero=>simpa only [Nat.add_zero,List.getElem_cons_zero] using saved.1
    | succ i=>simpa only [show d+1+i=d+(i+1) by omega,List.getElem_cons_succ] using (ih (d+1) saved.2 i (by simp at hi;omega))

structure Captured (s:MachineState) (z:Logical.Layer) (paths:List (List Nat)) : Prop where
  length : paths.length=z.len
  row (j:Fin z.len) : let xs:=paths[j.val]'(by rw [length];exact j.isLt)
                      xs.length=z.cap j.val+1 ∧ stored s j.val 0 xs
  canonical (j:Fin z.len) : ∀v∈paths[j.val]'(by rw [length];exact j.isLt),v<Logical.ChainSize

def digitChoice (r:Bool) (k:Fin 4) (rank i:Nat) : Fin 70 :=
  if live:i<(params r k.val).len then
    ⟨Logical.digits (params r k.val) rank i,by
      have v:=digits_le r k rank ⟨i,live⟩
      have c:∀(r:Bool)(k:Fin 4)(j:Fin (params r k.val).len),(params r k.val).cap j.val<70:=by decide +kernel
      exact lt_of_le_of_lt v (c r k ⟨i,live⟩)⟩
  else 0

def selectedAt (m:MachineState) (start:Nat) (xs:List Nat) : Prop :=
  ∀j:Fin xs.length,loaded m (dest (start+j.val))=nodeOf xs[j.val]

theorem selected_copy (s:MachineState) (r:Bool) (k:Fin 4) (rank:Nat) (paths:List (List Nat))
    (p:s.pc=0x1d44#64) (cr:Cursors s 0 (params r k.val).len (countBase r k))
    (cap:Captured s (params r k.val) paths)
    (bytes:∀i,i<(params r k.val).len→s.getByte (digits i)=BitVec.ofNat 8 (Logical.digits (params r k.val) rank i)) :
    let z:=params r k.val
    let u:=iter s z.len
    Steps signImage s (17*z.len) (23*z.len) u ∧ u.pc=0x1d88#64 ∧
       selectedAt u (countBase r k) (selectedNodes z paths rank) ∧
       (∀x,¬range (countBase r k) z.len x→u.getMem x=s.getMem x) :=by
  let z:=params r k.val
  let ds:=digitChoice r k rank
  have pos:=sizes r k
  have choice(i:Nat)(hi:i<z.len):(ds i).val=Logical.digits z rank i:=by simp [ds,digitChoice,hi,z] at *
  have dig:DigitsAt s ds 0 z.len := by
    intro j _ hi;rw [choice j.val hi];exact bytes j.val hi
  obtain ⟨steps,back,copy,frame⟩:=copy_all s ds 0 (countBase r k) z.len (by rw [if_neg (Nat.ne_of_gt pos.1 : z.len≠0)];exact p)
    (by simpa only [Nat.zero_add] using cr) (by simpa only [Nat.zero_add] using pos.2.1) pos.2.2 (by simpa only [Nat.zero_add] using dig)
  refine ⟨steps,back,?_,frame⟩
  intro j
  have hi:j.val<z.len:=by have b:=j.isLt;simpa only [selectedNodes,List.length_ofFn] using b
  let idx:Fin z.len:=⟨j.val,hi⟩
  let xs:=paths[j.val]'(by rw [cap.length];exact hi)
  obtain ⟨len,held⟩:=cap.row idx
  have dsmall:Logical.digits z rank j.val<xs.length:=by
    have low:Logical.digits z rank j.val≤z.cap j.val:=digits_le r k rank idx
    have ex:xs.length=z.cap j.val+1:=len
    omega
  have now:=stored_get s j.val 0 xs held _ dsmall
  have eq:(selectedNodes z paths rank)[j.val]=xs[Logical.digits z rank j.val]:=by
    simp only [selectedNodes,List.getElem_ofFn,List.getElem?_eq_getElem (by rw [cap.length];exact hi),Option.bind_some,
      List.getElem?_eq_getElem dsmall,Option.getD_some,xs]
  rw [eq]
  have get:loaded (iter s z.len) (dest (countBase r k+j.val))=atNode s j.val (Logical.digits z rank j.val):=by
    simpa only [Nat.zero_add,choice j.val hi,loaded,atNode] using copy j.val hi
  exact get.trans (by simpa only [Nat.zero_add] using now)

#check selected_copy
end ShrincsGolfCandidate.Caps2833.Signer.CopyDigit
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Chain
set_option autoImplicit false
set_option maxHeartbeats 600000
theorem record_get (s:MachineState) (lim:Nat→Nat) (k:Nat) (xs:List ChainResult) (h:records s lim k xs)
    (j:Nat) (idx:j<xs.length) : xs[j].path.length=lim (k+j)+1 ∧ stored s (k+j) 0 xs[j].path ∧ ∀v∈xs[j].path,v<ChainSize:=by
  induction xs generalizing k j with
  | nil=>simp at idx
  | cons a xs ih=>
    cases j with
    | zero=> simpa only [Nat.add_zero,List.getElem_cons_zero] using And.intro h.1 (And.intro h.2.1 h.2.2.1)
    | succ j=>simpa only [show k+1+j=k+(j+1) by omega,List.getElem_cons_succ] using ih (k+1) h.2.2.2 j (by simp at idx;omega)

theorem captured_rows (s:MachineState) (z:Layer) (xs:List ChainResult) (n:xs.length=z.len)
    (h:records s z.cap 0 xs) : CopyDigit.Captured s z (xs.map ChainResult.path) :=by
  refine ⟨by simp [n],?_,?_⟩
  · intro j
    have v:=record_get s z.cap 0 xs h j.val (by rw [n];exact j.isLt)
    simpa only [List.getElem_map,Nat.zero_add] using And.intro v.1 v.2.1
  · intro j
    simpa only [List.getElem_map] using (record_get s z.cap 0 xs h j.val (by rw [n];exact j.isLt)).2.2

theorem captured_keep {s t:MachineState} (r:Bool) (k:Fin 4) (xs:List (List Nat)) (h:CopyDigit.Captured s (params r k.val) xs)
    (f:∀(ch:Fin 23)(d:Fin 70)(j:Fin 3),t.getMem (location ch d j)=s.getMem (location ch d j)) :
    CopyDigit.Captured t (params r k.val) xs :=by
  let z:=params r k.val
  have bound:∀(r:Bool)(k:Fin 4),(params r k.val).len≤23:=by decide +kernel
  have digits:∀(r:Bool)(k:Fin 4)(j:Fin (params r k.val).len),(params r k.val).cap j.val<70:=by decide +kernel
  refine ⟨h.length,?_,h.canonical⟩
  intro i
  obtain ⟨size,old⟩:=h.row i
  have live:=i.isLt
  have small:=bound r k
  let ch:Fin 23:=⟨i.val,by omega⟩
  refine ⟨size,stored_congr ch 0 _ ?_ (f ch) old⟩
  rw [size];have d:=digits r k i;omega

#check captured_keep
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical OracleComp OracleSpec
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure CapturedLeaf (entry start t : MachineState) (r:Bool) (k:Fin 4) (x : LeafResult) : Prop where
  back : t.pc=(start.getReg .x1 &&& 0xfffffffffffffffe#64)
  sp : t.getReg .x2=0xdffd90#64
  raw : (t.getMem LeafHash.result,t.getMem (LeafHash.result+8),t.getMem (LeafHash.result+16))=Projection.triple 48 x.raw
  registers(q:Reg)(o:Nat)(save:LeafHash.slot q=some o):t.getReg q=entry.getReg q
  mem(a:Word)(range:LeafHash.Outside a)(outside:a.toNat<0x30000 ∨ 0x40000≤a.toNat):t.getMem a=start.getMem a
  recorded : CopyDigit.Captured t (params r k.val) x.paths

theorem captured_body (entry s:MachineState) (seeds:StartFn) (r:Bool) (k:Fin 4) (tree lf origin:Nat) (cap:Word)
    (pc:s.pc=0x2410#64) (zero:s.getReg .x30=0#64)
    (st:Capturing s k.val lf tree origin (params (leafRoute r k.val lf) k.val).len cap)
    (data:Material s origin (params (leafRoute r k.val lf) k.val).len cap
      (params (leafRoute r k.val lf) k.val).cap (seeds (leafRoute r k.val lf) k.val tree lf))
    (readonly:∀j,j<(params (leafRoute r k.val lf) k.val).len→0x40000≤(alignToDword (capAt cap j)).toNat)
    (initialPart:LeafPrefix.State s [] (params (leafRoute r k.val lf) k.val).len k.val lf tree)
    (out:s.getReg .x6=LeafHash.result) (saves:LeafHash.Saved entry s) :
    SimRun signImage s (leafProgram seeds r k.val tree lf) (2200*(params (leafRoute r k.val lf) k.val).len+35)
      (fun t ans fee=>CapturedLeaf entry s t (leafRoute r k.val lf) k ans ∧ fee.cycles≤12000*(params (leafRoute r k.val lf) k.val).len+826) := by
  let z:=params (leafRoute r k.val lf) k.val
  have pos:∀(r:Bool)(k:Fin 4),0<(params r k.val).len:=by intro r k;cases r <;>fin_cases k <;>decide +kernel
  have nz:z.len≠0:=Nat.ne_of_gt (pos _ _)
  have bd:=capture_batch s k.val lf tree origin z.len cap z.cap (seeds _ k.val tree lf) st data readonly [] 0 z.len rfl
    (Nat.zero_add _) (by simpa only [if_neg nz] using pc) zero initialPart
  let cont (xs:List ChainResult) : OracleComp HashSpec LeafResult := do
    let a←ask (leafQuery k.val lf tree (xs.map ChainResult.last))
    pure ⟨a,xs.map ChainResult.path⟩
  have all:=bd.bind (m₂:=35) (ideal₂:=cont) (P₂:=fun _ _ _ t x fee=>CapturedLeaf entry s t (leafRoute r k.val lf) k x ∧ fee.cycles=826)
    (fun t xs _ f _=>by
      have lst:LeafPrefix.State t (xs.map ChainResult.last) z.len k.val lf tree:=by simpa only [List.nil_append] using f.full
      have count:(xs.map ChainResult.last).length=z.len:=by simp [f.leaves]
      have size:(xs.map ChainResult.last).length≤23:=by rw [count];exact lst.bounds.2
      have saved:LeafHash.Saved entry t:=by
        intro q o sl
        have lim:512≤o ∧ o≤600:=by cases q <;>simp [LeafHash.slot] at sl <;>omega
        have area:Cold (LeafHash.sp+BitVec.ofNat 64 o):=by right;simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show LeafHash.sp.toNat=14678832 from rfl,show Chain.sp.toNat=14678832 from rfl];omega
        have beyond:0x40000≤(LeafHash.sp+BitVec.ofNat 64 o).toNat:=by simp only [BitVec.toNat_add,BitVec.toNat_ofNat,show LeafHash.sp.toNat=14678832 from rfl];omega
        exact (f.mem _ ⟨area,Or.inr beyond⟩).trans (saves q o sl)
      have ptr:t.getReg .x6=LeafHash.result:=(f.regs .x6 (by decide)).trans out
      have q:=LeafHash.final_state t f.endAt f.control.stack ptr k.val lf tree _ size (lst.finished count)
      let finish : Dig→LeafResult:=fun a=>⟨a,xs.map ChainResult.path⟩
      have mapped:=q.map finish
      rw [map_eq_bind_pure_comp] at mapped
      apply mapped.conseq (by decide)
      rintro u val cost ⟨a,⟨rfl,rfl⟩,rfl⟩ _
      let t0:=b252c t
      let v:=writeHash t0 a
      have vsp:v.getReg .x2=LeafHash.sp:=(writeHash_getReg _ _ _).trans f.control.stack
      have ra:v.getReg .x1=s.getReg .x1:=(writeHash_getReg t0 a .x1).trans ((show t0.getReg .x1=t.getReg .x1 from rfl).trans (f.regs .x1 (by decide)))
      obtain ⟨stk,ret⟩:=LeafHash.return_abi v vsp
      refine ⟨⟨ret.trans (congrArg (· &&& 0xfffffffffffffffe#64) ra),stk,LeafHash.raw_node _ _ f.control.stack ptr f.control.factor,
        LeafHash.saved_regs _ _ _ f.control.stack ptr saved,?_,?_⟩,rfl⟩
      · intro x hx beyond
        have cold:Cold x:=by unfold LeafHash.Outside at hx;unfold Cold;change x.toNat<14678832 ∨ 14678832+512≤x.toNat;change x.toNat<14678832 ∨ (14678832+608≤x.toNat ∧ _) at hx;omega
        exact (LeafHash.frame_out _ _ f.control.stack ptr _ hx).trans (f.mem x ⟨cold,beyond⟩)
      · apply captured_keep (leafRoute r k.val lf) k _ (captured_rows t z xs f.leaves f.recorded)
        intro ch digit part
        exact LeafHash.frame_out _ _ f.control.stack ptr _ (Or.inl (Chain.tap_span ch.val digit.val ch.isLt digit.isLt part).2))
  apply all.conseq (Nat.le_refl _)
  rintro t x cost ⟨u,ys,c1,c2,h,_,⟨final,bill⟩,_,rfl⟩ _
  exact ⟨final,by have a:=h.time;change c1.cycles+c2.cycles≤12000*z.len+826;omega⟩

#check captured_body
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.Private
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure CaptureResult (s t:MachineState) (r:Bool) (k:Fin 4) (x:LeafResult) : Prop where
  back : t.pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64)
  sp : t.getReg .x2=LeafPrologue.caller
  raw : (t.getMem LeafHash.result,t.getMem (LeafHash.result+8),t.getMem (LeafHash.result+16))=Projection.triple 48 x.raw
  registers(q:Reg)(o:Nat)(save:LeafHash.slot q=some o):t.getReg q=s.getReg q
  mem(a:Word)(range:LeafHash.Outside a)(outside:a.toNat<0x30000 ∨ 0x40000≤a.toNat):t.getMem a=s.getMem a
  recorded : CopyDigit.Captured t (params r k.val) x.paths

theorem capturing_run (s:MachineState) (pc:s.pc=0x2298#64) (seeds:StartFn) (r:Bool) (k:Fin 4) (lf tree:Nat) (sel:Word)
    (env:Arguments s (leafRoute r k.val lf) k lf tree sel) (small:lf<2^20) (chosen:sel=.ofNat 64 lf)
    (rom:(s.getWord32 (LeafPrologue.lenSlot (leafRoute r k.val lf) k)).toNat=(params (leafRoute r k.val lf) k.val).len)
    (pool:Private.Material s (Pool.base (leafRoute r k.val lf) k lf) (params (leafRoute r k.val lf) k.val).len
      (LeafBegin.capSrc (leafRoute r k.val lf) k) (params (leafRoute r k.val lf) k.val).cap (seeds (leafRoute r k.val lf) k.val tree lf)) :
    SimRun signImage s (leafProgram seeds r k.val tree lf) (107+2200*(params (leafRoute r k.val lf) k.val).len)
      (fun t ans fee=>CaptureResult s t (leafRoute r k.val lf) k ans ∧ fee.cycles≤1000000) :=by
  let rt:=leafRoute r k.val lf
  let a:=bodyEntry s rt k
  obtain ⟨boot,ready⟩:=capture_open s pc rt k lf tree sel env small chosen rom
  have data:=material_ready rt k _ _ _ pool ready.mem
  have high:∀(r:Bool)(k:Fin 4)(i:Fin 23),0x40000≤(alignToDword (Private.capAt (LeafBegin.capSrc r k) i.val)).toNat:=by decide +kernel
  have within:∀j,j<(params rt k.val).len→0x40000≤(alignToDword (Private.capAt (LeafBegin.capSrc rt k) j)).toNat:=by
    intro j h
    exact high rt k ⟨j,lt_of_lt_of_le h ready.initialPart.bounds.2⟩
  have work:=Private.captured_body s a seeds r k tree lf _ _ ready.pc ready.zero ready.static data within ready.initialPart ready.output ready.saved
  apply (SimRun.steps_then boot work).conseq (by split <;> omega)
  rintro t ans fee ⟨c,⟨h,time⟩,_,rfl⟩ _
  have max:(params (leafRoute r k.val lf) k.val).len≤23:=ready.initialPart.bounds.2
  refine ⟨⟨h.back.trans (congrArg (· &&& 0xfffffffffffffffe#64) ready.ra),h.sp,h.raw,h.registers,?_,h.recorded⟩,?_⟩
  · intro x hx beyond
    have low:LeafInitialize.away x:=by rcases hx with lo|hi;exact Or.inl lo;exact Or.inr hi.1
    exact (h.mem x hx beyond).trans (ready.mem x low)
  · change 34+(if LeafBegin.branch rt k then 47 else 46)+c.cycles≤1000000;split <;>omega

#check capturing_run
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev rowBase (off:Nat)(r:Bool):Word:=address (off+(if r then 16 else 0))
abbrev offset (k:Fin 4):Word:=W (4*k.val)
abbrev dSlot (r:Bool)(k:Fin 4):Word:=address (DD_offset+4*layer r k)
abbrev prep(s:MachineState):=b1b10 (b1af4 (b1af0 (b1ae4 s)))
structure Pointers(s:MachineState)(r:Bool)(k:Fin 4):Prop where
  stack:s.getReg .x2=sp
  signMask:s.getMem (sp+88#64)=0xffffffff#64
  base:s.getMem (sp+56#64)=rowBase HHBASE_offset r
  divBase:s.getMem (sp+48#64)=rowBase DD_offset r
  k:s.getReg .x21=offset k
  dest:s.getReg .x8=0x11810#64
  stride:s.getReg .x26=24#64

theorem base_add (r:Bool)(k:Fin 4):
  rowBase HHBASE_offset r+offset k=Heap.hhAddress r k ∧ rowBase DD_offset r+offset k=dSlot r k ∧
  accessValid (Heap.hhAddress r k) 4=true ∧ accessValid (dSlot r k) 4=true:=by decide +revert +kernel

private theorem w32 (s:MachineState)(x:Word)(n:Nat)(v:(s.getWord32 x).toNat=n)(size:n<2^64):
    LoadKind.read s x .wu=W n:=by
  apply BitVec.eq_of_toNat_eq
  change ((s.getWord32 x).zeroExtend 64).toNat=_
  rw [BitVec.toNat_setWidth,v];rfl

theorem base_fetch (s:MachineState)(pc:s.pc=0x1ae4#64)(r:Bool)(k:Fin 4)(ptr:Pointers s r k)(rom:rodata s):
    let u:=b1af0 (b1ae4 s)
    Steps signImage s 4 4 u ∧ u.pc=0x1af4#64 ∧ u.getReg .x23=W (Heap.firstSlot r k) ∧ u.getReg .x29=0xffffffff#64:=by
  let t:=b1ae4 s
  have one:=b1ae4_steps s pc (by simp [Result.obligs,b1ae4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr.stack,sp] <;>decide)
  have addr:t.getReg .x10=Heap.hhAddress r k:=by change s.getMem (s.getReg .x2+56#64)+s.getReg .x21=_;rw [ptr.stack,ptr.base,ptr.k];exact (base_add r k).1
  have zr(a:Word):a+signExtend12 0#12=a:=by rw [show signExtend12 0#12=0#64 from rfl,BitVec.add_zero]
  have two:=b1af0_steps t rfl (by rw [zr,addr];exact (base_add r k).2.2.1)
  have v:(s.getWord32 (Heap.hhAddress r k)).toNat=Heap.firstSlot r k:=(layout_loaded rom r k).2.2.2.2.2.2
  have mem:t.getWord32 (Heap.hhAddress r k)=s.getWord32 (Heap.hhAddress r k):=by unfold MachineState.getWord32;rw [show ∀a,t.getMem a=s.getMem a from fun _=>rfl]
  refine ⟨one.trans two,rfl,?_,?_⟩
  · change LoadKind.read t (t.getReg .x10+signExtend12 0#12) .wu=_;rw [zr,addr];exact w32 t _ _ ((congrArg BitVec.toNat mem).trans v) (by have a:=(Heap.room r k).1;omega)
  · change s.getMem (s.getReg .x2+88#64)=_;rw [ptr.stack,ptr.signMask]

theorem fetch_words (s:MachineState)(pc:s.pc=0x1af4#64)(r:Bool)(k:Fin 4)(x:Nat)(ptr:Pointers s r k)(rom:rodata s)
    (read:(s.getMem (Heap.output (Heap.firstSlot r k)),s.getMem (Heap.output (Heap.firstSlot r k)+8#64),s.getMem (Heap.output (Heap.firstSlot r k)+16#64))=Heap.merkleValue x)
    (head:s.getReg .x23=W (Heap.firstSlot r k)):
    let u:=b1b10 (b1af4 s)
    Steps signImage s 8 11 u ∧ u.pc=0x1b14#64 ∧ (u.getReg .x10,u.getReg .x13,u.getReg .x12)=Heap.merkleValue x ∧ u.getReg .x11=W (params r k.val).divisor:=by
  let t:=b1af4 s
  have a:W (Heap.firstSlot r k)*24#64+0x11810#64=Heap.output (Heap.firstSlot r k):=by cases r <;>fin_cases k <;>decide +kernel
  have atCell(j:Fin 3):accessValid (Heap.output (Heap.firstSlot r k)+BitVec.ofNat 64 (8*j.val)) 8=true:=by cases r <;>fin_cases k <;>fin_cases j <;>decide +kernel
  have one:=b1af4_steps s pc (by simp only [Result.obligs,b1af4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,ptr.stack,ptr.stride,ptr.dest,head,BitVec.add_zero,a]
                                 exact ⟨by decide, atCell 1,atCell 2,by simpa using atCell 0⟩)
  have addr:t.getReg .x11=dSlot r k:=by change s.getMem (s.getReg .x2+48#64)+s.getReg .x21=_;rw [ptr.stack,ptr.divBase,ptr.k];exact (base_add r k).2.1
  have zr(a:Word):a+signExtend12 0#12=a:=by rw [show signExtend12 0#12=0#64 from rfl,BitVec.add_zero]
  have two:=b1b10_steps t rfl (by rw [zr,addr];exact (base_add r k).2.2.2)
  have v:(s.getWord32 (dSlot r k)).toNat=(params r k.val).divisor:=(layout_loaded rom r k).2.2.1
  have mem:t.getWord32 (dSlot r k)=s.getWord32 (dSlot r k):=by unfold MachineState.getWord32;rw [show ∀a,t.getMem a=s.getMem a from fun _=>rfl]
  refine ⟨one.trans two,rfl,?_,?_⟩
  · change (s.getMem (s.getReg .x23*s.getReg .x26+s.getReg .x8),s.getMem (s.getReg .x23*s.getReg .x26+s.getReg .x8+8#64),s.getMem (s.getReg .x23*s.getReg .x26+s.getReg .x8+16#64))=_
    rw [ptr.stride,ptr.dest,head,a];exact read
  · change LoadKind.read t (t.getReg .x11+signExtend12 0#12) .wu=_
    rw [zr,addr];exact w32 t _ _ ((congrArg BitVec.toNat mem).trans v) (by cases r <;>fin_cases k <;>decide +kernel)
#print axioms fetch_words
end ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev replaced : List Reg := [.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x23,.x29]
abbrev bound (s:MachineState):=after (prep s)
structure Ready(s t:MachineState)(r:Bool)(k:Fin 4)(x:Nat):Prop where
 pc:t.pc=0x1ba0#64
 low:t.getMem (store k)=W (x/(params r k.val).divisor)
 high:t.getMem (store k+8#64)=W (x/(params r k.val).divisor/2^64)
 digit:t.getReg .x12=W (lastQ (params r k.val).divisor x)
 input:t.getReg .x10=W x
 den:t.getReg .x11=W (params r k.val).divisor
 next:t.getReg .x13=s.getMem (sp+32#64)+s.getReg .x21
 head:t.getReg .x23=W (Heap.firstSlot r k)
 mask:t.getReg .x29=0xffffffff#64
 regs:RegsPreserved replaced s t
 frame(a:Word)(lo:a≠store k)(hi:a≠store k+8#64):t.getMem a=s.getMem a

theorem loaded(s:MachineState)(pc:s.pc=0x1ae4#64)(r:Bool)(k:Fin 4)(x:Nat)(small:x<2^128)
    (ptr:Pointers s r k)(rom:rodata s)(read:(s.getMem (Heap.output (Heap.firstSlot r k)),s.getMem (Heap.output (Heap.firstSlot r k)+8#64),s.getMem (Heap.output (Heap.firstSlot r k)+16#64))=Heap.merkleValue x)
    (layer:s.getReg .x20=W k.val)(base:s.getMem (sp+40#64)=0x11ba0#64):
    Steps signImage s 47 71 (bound s) ∧ Ready s (bound s) r k x:=by
  let t:=b1af0 (b1ae4 s)
  obtain ⟨step1,pc1,head,mask⟩:=base_fetch s pc r k ptr rom
  have p1:Pointers t r k:=⟨ptr.stack,ptr.signMask,ptr.base,ptr.divBase,ptr.k,ptr.dest,ptr.stride⟩
  obtain ⟨step2,pc2,words,den⟩:=fetch_words t pc1 r k x p1 rom read head
  let u:=prep s
  obtain ⟨step3,w⟩:=run u r k x pc2 small words den mask ptr.stack layer base
  have low:u.getReg .x10=W x:=congrArg Prod.fst words
  have keep:RegsPreserved replaced s u:=by
    intro q h
    cases q <;> first | rfl | simp [replaced] at h
  refine ⟨(step1.trans step2).trans step3,w.pc,w.low,w.high,w.digit,(w.registers .x10 (by decide)).trans low,
    (w.registers .x11 (by decide)).trans den,w.next,(w.registers .x23 (by decide)).trans head,
    (w.registers .x29 (by decide)).trans mask,?_,w.frame⟩
  intro q h
  exact (w.registers q (by cases q <;>simp_all [replaced])).trans (keep q h)
#print axioms loaded
end ShrincsGolfCandidate.Caps2833.Signer.LimbDivision
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters LimbDivision
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev bSlot (r:Bool)(k:Fin 4):Word:=address (BOUND_offset+4*layer r k)
abbrev countPtr(r:Bool)(k:Fin 4):Word:=address (layerCount_offset+16*layer r k)
abbrev routeBits (r:Bool):Word:=if r then 4#64 else 0#64
abbrev start (s:MachineState):=b1ba4 (b1ba0 s)
theorem bound_add (r:Bool)(k:Fin 4):
  rowBase BOUND_offset r+offset k=bSlot r k ∧ accessValid (bSlot r k) 4=true ∧
  address layerCount_offset+((W k.val ||| routeBits r) <<<4)=countPtr r k ∧
  countPtr r k+8#64=address (layerCount_offset+16*layer r k+8) ∧ accessValid (countPtr r k) 8=true ∧ accessValid (countPtr r k+8#64) 8=true:=by
  decide +revert +kernel

theorem limits(r:Bool)(k:Fin 4):0<(params r k.val).block ∧ 183*(params r k.val).block<2^31 ∧
    0<(params r k.val).divisor ∧ (params r k.val).divisor<B:=by decide +revert +kernel

theorem scale(s:MachineState)(r:Bool)(k:Fin 4)(pc:s.pc=0x1ba0#64)(adr:s.getReg .x13=bSlot r k)(rom:rodata s):
    let b:=(params r k.val).block
    Steps signImage s 5 8 (start s) ∧ (start s).pc=0x1bb4#64 ∧ (start s).getReg .x31=W b ∧
    (start s).getReg .x1=W (183*b) ∧ (start s).getReg .x27=0#64:=by
  let b:=(params r k.val).block
  have zr(a:Word):a+signExtend12 0#12=a:=by rw [show signExtend12 0#12=0#64 from rfl,BitVec.add_zero]
  have first:=b1ba0_steps s pc (by rw [zr,adr];exact (bound_add r k).2.1)
  have read:(s.getWord32 (bSlot r k)).toNat=b:=(layout_loaded rom r k).2.2.2.2.1
  obtain ⟨pos,sm,_,_⟩:=limits r k
  have eq:s.getWord32 (bSlot r k)=.ofNat 32 b:=by
    apply BitVec.eq_of_toNat_eq;rw [read,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by change b<2^32;change 183*b<2^31 at sm;omega)]
  have out:(b1ba0 s).getReg .x31=W b:=by
    change (s.getWord32 (s.getReg .x13+signExtend12 0#12)).signExtend 64=_
    rw [zr,adr,eq,signed32 b (by change 183*b<2^31 at sm;omega)]
  have pc1:(b1ba0 s).pc=0x1ba4#64:=by change s.pc+4=_;rw [pc];rfl
  have second:=b1ba4_steps (b1ba0 s) pc1 (by trivial)
  have bn:W b≠0#64:=by intro he;have v:=congrArg BitVec.toNat he;change b%2^64=0 at v;change 183*b<2^31 at sm;change 0<b at pos;omega
  refine ⟨first.trans second,?_,out,?_,rfl⟩
  · change (if (b1ba0 s).getReg .x31==0#64 then _ else _)=_;rw [out];simp [bn,E.eval]
  · change (wordResult .mul (((b1ba0 s).getReg .x31).truncate 32) ((183#64).truncate 32)).signExtend 64=_
    rw [out,cut];change (BitVec.ofNat 32 b*BitVec.ofNat 32 183).signExtend 64=_
    rw [←BitVec.ofNat_mul,Nat.mul_comm b,signed32 _ sm]
#print axioms scale
end ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters LimbDivision
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev ptr(s:MachineState):Word:=s.getMem (s.getReg .x2+16#64)+((s.getReg .x20 ||| s.getMem (s.getReg .x2+24#64))<<<4)
structure Product(s:MachineState)(r:Bool)(k:Fin 4)(x:Nat):Prop where
 pc:s.pc=0x1be4#64
 table:RankArithmetic.value (s.getReg .x15) (s.getReg .x14)=(params r k.val).words
 factor:s.getReg .x10=W (x%(params r k.val).divisor)
 lo:s.getReg .x11=s.getReg .x14*s.getReg .x10
 hi:s.getReg .x12=rv64_mulhu (s.getReg .x15) (s.getReg .x10)

theorem read_count(s:MachineState)(r:Bool)(k:Fin 4)(x:Nat)(small:x<2^128)
    (pc:s.pc=0x1bb4#64)(stk:s.getReg .x2=sp)(layer:s.getReg .x20=W k.val)(route:s.getMem (sp+24#64)=routeBits r)
    (base:s.getMem (sp+16#64)=address layerCount_offset)(rom:rodata s)(n:s.getReg .x10=W x)
    (d:s.getReg .x11=W (params r k.val).divisor)(digit:s.getReg .x12=W (lastQ (params r k.val).divisor x))
    (mask:s.getReg .x29=0xffffffff#64):
    Steps signImage s 12 21 (b1bb4 s) ∧ Product (b1bb4 s) r k x:=by
  obtain ⟨_,_,eq,hi,loAd,hiAd⟩:=bound_add r k
  have adr:ptr s=countPtr r k:=by rw [ptr,stk,layer,route,base,eq]
  have ok:=b1bb4_steps s pc (by
    simp only [Result.obligs,b1bb4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,BitVec.add_zero,stk,layer,base,route,show (4#64).toNat%64=4 from rfl,eq]
    exact ⟨loAd,hiAd,by decide,by decide⟩)
  have tw:RankArithmetic.value (s.getMem (ptr s)) (s.getMem (ptr s+8#64))=(params r k.val).words:=by
    rw [adr,hi];exact (layout_loaded rom r k).2.2.2.1
  obtain ⟨_,_,dp,sm⟩:=limits r k
  refine ⟨ok,rfl,tw,?_,rfl,rfl⟩
  change (s.getReg .x10-s.getReg .x12*s.getReg .x11) &&& s.getReg .x29=_
  rw [n,d,digit,mask];exact remainder_mask _ _ dp sm small
#print axioms read_count
end ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters LimbDivision
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
abbrev productLo (s:MachineState):=s.getReg .x15*s.getReg .x10
abbrev productHi (s:MachineState):=s.getReg .x12+s.getReg .x11

theorem pair_value (lo hi:Word):RankArithmetic.value lo hi=WotsRank.Machine.pairNat lo hi:=by
  simp only [RankArithmetic.value,WotsRank.Machine.pairNat];omega

theorem integer (s:MachineState)(r:Bool)(k:Fin 4)(x:Nat)(p:Product s r k x):
  RankArithmetic.value (productLo s) (productHi s)=x%(params r k.val).divisor*(params r k.val).words:=by
  let z:=params r k.val
  have divs:=layerFacts r k
  have small:x%z.divisor<2^64:=by
    obtain ⟨_,_,dp,sm⟩:=limits r k;have h:x%z.divisor<z.divisor:=Nat.mod_lt x dp;change z.divisor<2^32 at sm;omega
  have g:(s.getReg .x10).toNat=x%z.divisor:=by rw [p.factor,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  have v:WotsRank.Machine.pairNat (s.getReg .x15) (s.getReg .x14)=z.words:=(pair_value _ _).symm.trans p.table
  have room:WotsRank.Machine.pairNat (s.getReg .x15) (s.getReg .x14)*(s.getReg .x10).toNat<2^128:=by
    rw [v,g]
    have bound:z.words*z.divisor<MerkleSize:=divs.2.2.2.2.2.2.1
    have lt:=Nat.mod_lt x divs.1
    exact lt_trans (lt_of_le_of_lt (Nat.mul_le_mul_left z.words (Nat.le_of_lt lt)) bound) (by decide)
  have both:=Verify.Reconstruct.pair_mul (s.getReg .x15) (s.getReg .x14) (s.getReg .x10) room
  rw [v,g] at both
  rw [pair_value,productHi,p.lo,p.hi]
  exact both.trans (Nat.mul_comm _ _)

theorem frame_tag (lf:Nat)(h:lf<1024)(k:Fin 4):
  (W (36+256*k.val)+((W lf <<<32) >>>20))=W (Digest.tag k.val lf 0):=by
  have a:lf<2^64:=by omega
  have sm:lf*2^32<2^64:=by omega
  have sh:((W lf <<<32) >>>20)= W (4096*lf):=by
    apply BitVec.eq_of_toNat_eq
    simp only [W,BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt sm,Nat.mod_eq_of_lt (by omega:4096*lf<2^64)]
    omega
  rw [sh,←BitVec.ofNat_add];simp [Digest.tag,W]
#print axioms integer
end ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafCall
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open ShrincsGolfCandidate.Caps2833.Verify
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

structure Mode (s t:MachineState) (rt:Bool) (k:Fin 4) (lf:Nat) (sel:Word) (x:LeafResult) : Prop where
  back : t.pc=(s.getReg .x1 &&& 0xfffffffffffffffe#64)
  sp : t.getReg .x2=LeafPrologue.caller
  raw : (t.getMem LeafHash.result,t.getMem (LeafHash.result+8),t.getMem (LeafHash.result+16))=Projection.triple 48 x.raw
  registers(q:Reg)(o:Nat)(save:LeafHash.slot q=some o):t.getReg q=s.getReg q
  mem(a:Word)(range:LeafHash.Outside a)(outside:sel=.ofNat 64 lf → a.toNat<0x30000 ∨ 0x40000≤a.toNat):t.getMem a=s.getMem a
  recorded : sel=.ofNat 64 lf → CopyDigit.Captured t (params rt k.val) x.paths

theorem dispatch (s:MachineState) (pc:s.pc=0x2298#64) (seeds:StartFn) (r:Bool) (k:Fin 4) (lf tree:Nat) (sel:Word)
    (env:Arguments s (leafRoute r k.val lf) k lf tree sel) (small:lf<2^20)
    (rom:(s.getWord32 (LeafPrologue.lenSlot (leafRoute r k.val lf) k)).toNat=(params (leafRoute r k.val lf) k.val).len)
    (pool:Private.Material s (Pool.base (leafRoute r k.val lf) k lf) (params (leafRoute r k.val lf) k.val).len
      (LeafBegin.capSrc (leafRoute r k.val lf) k) (params (leafRoute r k.val lf) k.val).cap (seeds (leafRoute r k.val lf) k.val tree lf)) :
    SimRun signImage s (leafProgram seeds r k.val tree lf) (107+2200*(params (leafRoute r k.val lf) k.val).len)
      (fun t ans fee=>Mode s t (leafRoute r k.val lf) k lf sel ans ∧ fee.cycles≤1000000) :=by
  by_cases chosen:sel=.ofNat 64 lf
  · apply (capturing_run s pc seeds r k lf tree sel env small chosen rom pool).conseq (Nat.le_refl _)
    rintro u x fee ⟨h,time⟩ _
    exact ⟨⟨h.back,h.sp,h.raw,h.registers,fun a range outside=>h.mem a range (outside chosen),fun _=>h.recorded⟩,time⟩
  · apply (run s pc seeds r k lf tree sel env small chosen rom pool).conseq (by omega)
    rintro u x fee ⟨h,time⟩ _
    exact ⟨⟨h.back,h.sp,h.raw,h.registers,fun a range _=>h.mem a range,fun eq=>False.elim (chosen eq)⟩,time⟩

#print axioms dispatch
end ShrincsGolfCandidate.Caps2833.Signer.SignLeaf.LeafCall
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LeafSite
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes SignLeaf
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def quiet(a:Word):Prop:= (0x40000≤a.toNat ∧ a.toNat<0xdffb30) ∨ 0xe00000≤a.toNat
structure Resident (s:MachineState) (seeds:StartFn) (r:Bool) (k:Fin 4) (tree:Nat):Prop where
  len (j:Nat)(hj:j<leafCount r k.val) : let cls:=leafRoute r k.val j
      (s.getWord32 (LeafPrologue.lenSlot cls k)).toNat=(params cls k.val).len
  pool (j:Nat)(hj:j<leafCount r k.val) : let rt:=leafRoute r k.val j
      Private.Material s (Pool.base rt k j) (params rt k.val).len (LeafBegin.capSrc rt k)
         (params rt k.val).cap (seeds rt k.val tree j)

theorem Resident.keep {s t:MachineState} {seeds:StartFn} {r:Bool} {k:Fin 4} {tree:Nat}
    (a:Resident s seeds r k tree) (frame:∀x,quiet x→t.getMem x=s.getMem x):Resident t seeds r k tree:=by
  have cap:∀(b:Bool)(l:Fin 4)(i:Fin 23),quiet (alignToDword (Private.capAt (LeafBegin.capSrc b l) i.val)):=by unfold quiet;decide +kernel
  have ll:∀(b:Bool)(l:Fin 4),quiet (alignToDword (LeafPrologue.lenSlot b l)):=by unfold quiet;decide +kernel
  have size:∀(b:Bool)(l:Fin 4),(params b l.val).len≤23:=by decide +kernel
  have same(p:Word)(live:quiet (alignToDword p)):t.getWord32 p=s.getWord32 p:=by
    unfold MachineState.getWord32;rw [frame _ live]
  constructor
  · intro j hj;dsimp only;rw [same _ (ll _ _)];exact a.len j hj
  · intro j hj;let rt:=leafRoute r k.val j;let o:=Pool.base rt k j
    have old:=a.pool j hj
    refine ⟨old.room,old.widths,?_,old.span,old.valid,?_⟩
    · intro ch lim
      let i:Fin 23:=⟨ch,lt_of_lt_of_le lim (size rt k)⟩
      rw [same _ (cap rt k i)];exact old.word ch lim
    · intro ch lim
      change ch<(params rt k.val).len at lim
      have room:o+(params rt k.val).len≤23552:=old.room
      have live(i:Fin 3):quiet (SeedLoad.addr (o+ch)+BitVec.ofNat 64 (8*i.val)):=by
        left;have off:=i.isLt
        simp only [SeedLoad.addr,←BitVec.ofNat_add,BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega)];omega
      have ro:quiet (SeedLoad.addr (o+ch)):=by simpa using live 0
      change (t.getMem (SeedLoad.addr (o+ch)),t.getMem (SeedLoad.addr (o+ch)+8),t.getMem (SeedLoad.addr (o+ch)+16))=_
      rw [frame _ ro,frame _ (show quiet (SeedLoad.addr (o+ch)+8) from live 1), frame _ (show quiet (SeedLoad.addr (o+ch)+16) from live 2)]
      exact old.pool ch lim

theorem quiet_leaf (a:Word) (h:quiet a) : LeafHash.Outside a ∧ 0x40000≤a.toNat:=by
  unfold quiet at h;unfold LeafHash.Outside
  change (a.toNat<0xdffb30 ∨ (0xdffb30+608≤a.toNat ∧ (a.toNat<0xdffdc8 ∨ 0xdffdc8+24≤a.toNat))) ∧ _
  omega

theorem outside_node (j:Fin 2048) (a:Word) (hi:0x30000≤a.toNat) : away (arena j) a:=by
  have ex(i:Fin 3):a≠arena j+BitVec.ofNat 64 (8*i.val):=by intro eq;rw [eq] at hi;exact (Nat.not_lt.mpr hi) (span j i).2
  exact ⟨by simpa using ex 0,ex 1,ex 2⟩

#print axioms Resident.keep
end ShrincsGolfCandidate.Caps2833.Signer.LeafSite
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.LeafSite
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical TreeNodes SignLeaf
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev opSteps(k:Fin 4):=if k.val=3 then 8 else 6
abbrev called(s:MachineState)(k:Fin 4)(j:Nat):=b15ec (select s k j)
structure Sent (s t:MachineState) (r:Bool) (k:Fin 4) (j tree:Nat) (sel:Word) : Prop where
  pc : t.pc=0x2298#64
  ra : t.getReg .x1=0x161c#64
  args : LeafCall.Arguments t (leafRoute r k.val j) k j tree sel
  dst : t.getReg .x18=arena (Heap.leaf r k.val j)
  cursor : Roster t r k j tree sel
  mem(a:Word):t.getMem a=s.getMem a

theorem leaf_limit (r:Bool)(k:Fin 4):leafCount r k.val≤1024:=by decide +revert +kernel

theorem heap_limit (r:Bool)(k:Fin 4)(j:Nat)(active:j<leafCount r k.val):Heap.leaf r k.val j<2048:=by
  by_cases top:k.val=3
  · have limit:j<318:=by simpa [leafCount,top] using active
    unfold Heap.leaf;rw [if_pos top];split <;>omega
  · have act:j<2^height r k.val:=by simpa [leafCount,top] using active
    have cap:=leaf_limit r k;rw [leafCount,if_neg top] at cap
    rw [Heap.leaf,if_neg top];omega

theorem enter (s:MachineState) (pc:s.pc=0x163c#64) (r:Bool) (k:Fin 4) (j tree:Nat) (sel:Word)
    (active:j<leafCount r k.val) (ro:Roster s r k j tree sel):
    let t:=called s k j
    Steps signImage s (opSteps k+12) (opSteps k+15) t ∧ Sent s t r k j tree sel:=by
  let a:=select s k j
  have branch:Steps signImage s (opSteps k) (opSteps k) a ∧ a.pc=0x15ec#64 ∧ Input a r k j tree sel ∧
      Roster a r k j tree sel ∧ (∀x,a.getMem x=s.getMem x):=by
    by_cases top:k.val=3
    · have small:j<318:=by simpa [leafCount,top] using active
      simpa only [opSteps,if_pos top] using top_route s pc r k ⟨j,small⟩ tree sel ro top
    · simpa only [a,select,opSteps,if_neg top] using lower_route s pc r k j tree sel ro top
  obtain ⟨front,loc,env,rr,mem0⟩:=branch
  obtain ⟨steps,back,ra,args,dst,selected,mem,regs⟩:=call a loc r k j tree sel env (heap_limit _ _ _ active)
  let t:=b15ec a
  have kept(q:Reg)(outside:q∉[.x1,.x10,.x12,.x13,.x14,.x16,.x17,.x18,.x26]):t.getReg q=a.getReg q:=regs q outside
  have ro':Roster t r k j tree sel:=
    ⟨(kept _ (by decide)).trans rr.stack,(kept _ (by decide)).trans rr.multiplier,(kept _ (by decide)).trans rr.pool,
     (kept _ (by decide)).trans rr.layer,(kept _ (by decide)).trans rr.leaf,(kept _ (by decide)).trans rr.treeId,selected,
     (kept _ (by decide)).trans rr.count,(kept _ (by decide)).trans rr.split,(kept _ (by decide)).trans rr.high,(kept _ (by decide)).trans rr.depth,(kept _ (by decide)).trans rr.root,
     fun h=>(mem _).trans (rr.bias h),fun h=>(mem _).trans (rr.routeWord h)⟩
  exact ⟨front.trans steps,back,ra,args,dst,ro',fun x=>(mem x).trans (mem0 x)⟩

#print axioms enter
end ShrincsGolfCandidate.Caps2833.Signer.LeafSite
end

section
namespace ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical Parameters LimbDivision
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
abbrev done(s:MachineState):=b1c14 (b1be4 s)
abbrev fuel(r:Bool)(k:Fin 4):=183*(params r k.val).block
structure Message(s:MachineState)(child:Dig):Prop where
 limb0 :s.getMem (sp+192#64)=child.extractLsb' 0 64
 limb1 :s.getMem (sp+184#64)=child.extractLsb' 64 64
 limb2 :s.getMem (sp+176#64)=child.extractLsb' 128 64
 limb3 :s.getMem (sp+168#64)=child.extractLsb' 192 64

private theorem finite_left(r:Bool)(k:Fin 4):
  let v:=W (fuel r k)
  let bit:Word:=if v.ult 1#64 then 1#64 else 0#64
  ((((wordResult .add (v.truncate 32) (bit.truncate 32)).signExtend 64)<<<32)>>>32)=v ∧
  fuel r k≠0:=by decide +revert +kernel

theorem loop_head(s:MachineState)(p:Logical.Position)(k:Fin 4)(x:Nat)(child:Dig)
    (pr:Product s (route p) k x)(stk:s.getReg .x2=sp)(duration:s.getReg .x1=W (fuel (route p) k))
    (counter:s.getReg .x27=0#64)(header:s.getMem (sp+120#64)=W (36+256*k.val))
    (leaf:s.getReg .x18=W (leafId p k))(tree:s.getReg .x9=W (treeId p k))(req:Message s child)
    (modulus:s.getReg .x24=36079#64)(mult:s.getReg .x25=22193#64):
    Steps signImage s 13 16 (done s) ∧ Digest.LoopHead (done s) p k child (productLo s) (productHi s) 0 (fuel (route p) k) ∧
      RankArithmetic.value (productLo s) (productHi s)=x%(params (route p) k.val).divisor*(params (route p) k.val).words:=by
  let r:=route p
  let t:=b1be4 s
  have one:=b1be4_steps s pr.pc (by simp [Result.obligs,b1be4Sym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,stk,sp] <;>decide)
  have last:=b1c14_steps t rfl (by trivial)
  obtain ⟨left,fn⟩:=finite_left r k
  have small:leafId p k<1024:=lt_of_lt_of_le (selected_lf_lt p k) (LeafSite.leaf_limit r k)
  refine ⟨one.trans last,⟨⟨stk,modulus,mult,?_,?_,pr.table,rfl⟩,?_,counter,?_,?_,tree,req.limb0,req.limb1,req.limb2,req.limb3⟩,integer s r k x pr⟩
  · change productLo s ^^^ 0xffffffffffffffff#64= ~~~productLo s;exact BitVec.xor_allOnes
  · change productHi s ^^^ 0xffffffffffffffff#64= ~~~productHi s;exact BitVec.xor_allOnes
  · rw [if_neg fn];rfl
  · change ((((wordResult .add ((s.getReg .x1).truncate 32) ((if (s.getReg .x1).ult 1#64 then 1#64 else 0#64).truncate 32)).signExtend 64)<<<32)>>>32)=_
    rw [duration];exact left
  · change s.getMem (s.getReg .x2+120#64)+((s.getReg .x18<<<32)>>>20)=_
    rw [stk,header,leaf];exact frame_tag _ small k
#print axioms loop_head
end ShrincsGolfCandidate.Caps2833.Signer.GrindSetup
end
