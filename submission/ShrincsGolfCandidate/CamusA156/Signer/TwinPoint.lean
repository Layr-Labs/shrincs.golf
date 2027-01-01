-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.BootFrame
import ShrincsGolfCandidate.CamusA156.Signer.Orchard.Head
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option linter.all false

-- ShrincsGolfCandidate.SignerBootAttempt
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 110000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open A156.Clock.Local.Data (word_read below above raw raw_eq length_bytes)
open A156.Assembly (candidate)
open Compress (toHash)
open Orchard (Static)
namespace Boot

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}


variable {sk : SecretKey} {msg : ShrincsGolf.Message} {book rest : List Nat}
    {buf : List Byte} {v : BitVec 256} {addr : Nat}

open A156.Flow A156.Paid A156.Frozen A156.Trace
variable {nodes : List Node} {pk : Pick} {j' : Nat}

open Orchard (header headPrice Retained)
variable {task : Code} {fee : Nat}

def Attempts (addr : Nat) (book : List Nat) (task : Code) (fee : Nat) :=
  ∀ (h : Hash) (sk : SecretKey) (msg : ShrincsGolf.Message) (nodes : List Node) (pk : Pick),
    (play h (retained (seedOf sk))).2=(nodes,some pk) →
    Scan.AttemptSpec h (Frame addr book (seedOf sk) nodes pk)
      (projectTop nodes pk).target msg task (Scan.tries sk nodes pk) fee

theorem prices : headPrice=286169208 ∧
    headPrice+(4+Scan.credit 1383559801 0) ≤ overhead := by decide +kernel

theorem prepare {o : Matched} (q : Attempts addr book task fee)
    (ready : Retained addr book sk msg s o)
    (ok : (play h (retained (seedOf sk))).2=o) :
    Scan.Prepared h task fee sk msg s o := by
  rcases o with ⟨nodes,_|pk⟩
  · exact ready.outcome
  · have f : Upper.Restored nodes s (some pk):=ready.outcome
    obtain ⟨a,b,c⟩:=f
    exact ⟨a,ready.scan,b,Frame addr book (seedOf sk) nodes pk,⟨Generate.Seed.of_input ready.scan.key,
      ready.static,ready.leaf,c⟩,q h sk msg nodes pk ok⟩

attribute [local irreducible] play retained topMatch topRows Setup.pages Scan.whole header

theorem prepares (h : Hash) (p : Scan.Input s sk msg)
    (a : Static s addr (Setup.pages .top++book))
    (q : Attempts addr book task fee) :
    Realizes h header s headPrice (play h (retained (seedOf sk)))
      (Scan.Prepared h task fee sk msg) := by
  obtain ⟨u,r,d⟩:=Orchard.header_run h p a
  exact ⟨u,r,prepare q d rfl⟩

theorem implementation
    (d : im.data=encode (Setup.pages .top++book)) (lo : toHash+64 ≤ dataBase im)
    (fit : im.data.length ≤ 2^24) (short : task.length ≤ 261600)
    (q : Attempts (dataBase im) book task fee)
    (budget : fee≤1383559801) :
    Scan.Implementation im header task headPrice fee := by
  refine ⟨short,?_,fun sk msg h=>prepares h (scan _ _ _) (page d lo fit) q⟩
  apply Nat.le_trans _ prices.2
  simp only [Scan.credit,Scan.perTry]
  omega

theorem sum_lengths (a b c d : Nat) (h : a+c<32) (x : b<1800) (y : d<61600) :
    a+b+c+d<63432:=by omega

theorem head_ok : Emit.valid header=true ∧ header.length<63432 := by
  have a:=Orchard.code_valid
  have b:=Upper.code_ok
  have c : Emit.valid (Orchard.initTop.reserve 6)=true ∧
      Emit.valid (Orchard.initMatch.reserve 8)=true ∧
      (Orchard.initTop.reserve 6).length+(Orchard.initMatch.reserve 8).length<32:=by decide +kernel
  simp only [header,Orchard.makeTop,Emit.valid_append,a.1,b.1,c.1,c.2.1,Bool.and_true,
    List.length_append,true_and]
  exact sum_lengths _ _ _ _ c.2.2 a.2 b.2

end Boot

end A156.Sign

end

-- ShrincsGolfCandidate.SignerBootCode
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open A156.Clock.Local.Data (word_read below above raw raw_eq length_bytes)
open A156.Assembly (candidate)
open Compress (toHash)
open Orchard (Static)
namespace Boot

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}


variable {sk : SecretKey} {msg : ShrincsGolf.Message} {book rest : List Nat}
    {buf : List Byte} {v : BitVec 256} {addr : Nat}

open Orchard (header)
variable {task : Code} {fee : Nat}

def attemptLen (n : Nat) := n+(Scan.save.reserve 18).length+Scan.conclude.length
def iterationLen (n : Nat) := (Scan.iteration []).length+n
def startLen (n : Nat) := Scan.kickoff.length+(7+iterationLen n)

def gates (n : Nat) : Bool :=
  Emit.valid [Scan.selected.code,jump (↑(attemptLen n)+2),jump 1] &&
  Emit.valid [Scan.finished.code,jump (-((↑(5:Nat):Int)+↑(iterationLen n)+1))] &&
  Emit.valid [Scan.available.code,jump (↑(startLen n)+2),jump 1]

theorem begin_len (task : Code) :
    (Scan.start task).length=startLen task.length := by
  rw [Scan.start,Scan.search,List.length_append,Batch.repeat_length,(Scan.lengths task).2];rfl

theorem scan_valid (valid : Emit.valid task=true) (checks : gates task.length=true) :
    Emit.valid (Scan.finish task)=true := by
  simp only [gates,Bool.and_eq_true] at checks
  obtain ⟨⟨a,b⟩,c⟩:=checks
  have ai : Emit.valid (Scan.attemptBlock task)=true := by
    rw [Scan.attemptBlock,Emit.valid_append,Emit.valid_append,Scan.fragments.2.1,valid,
      Scan.fragments.2.2];rfl
  have i : Emit.valid (Scan.iteration task)=true := by
    rw [Scan.iteration,Emit.valid_append,Emit.valid_append,Scan.fragments.1,Scan.decode]
    simp only [Bool.true_and]
    apply Batch.split_ok ai (by decide)
    rw [(Scan.lengths task).1];exact a
  have p : Emit.valid (Scan.start task)=true := by
    rw [Scan.start,Emit.valid_append,Scan.valid_kickoff,Bool.true_and]
    apply Batch.repeat_ok i
    rw [(Scan.lengths task).2];exact b
  apply Batch.split_ok p (by decide)
  rw [begin_len];exact c

def allCode (task : Code) := program (Scan.whole header task)

theorem all_valid (valid : Emit.valid task=true) (checks : gates task.length=true) :
    Emit.valid (allCode task)=true := by
  rw [allCode,program,Scan.whole,Emit.valid_append,Emit.valid_append,Emit.valid_append,
    head_ok.1,scan_valid valid checks]
  decide +kernel

theorem all_length (task : Code) : (allCode task).length < 64000+task.length := by
  have b:=head_ok.2
  have e : Scan.kickoff.length+(Scan.iteration []).length < 500:=by decide +kernel
  rw [allCode,program,Scan.whole,List.length_append,List.length_append,List.length_append,
    Scan.finish,Batch.split_length,begin_len,List.length_nil,startLen,iterationLen]
  have j : enter.length=2 ∧ leave.length=2:=by decide
  omega

end Boot

end A156.Sign

end

-- ShrincsGolfCandidate.SignerBootAll
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open A156.Clock.Local.Data (word_read below above raw raw_eq length_bytes)
open A156.Assembly (candidate)
open Compress (toHash)
open Orchard (Static)
namespace Boot

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}


variable {sk : SecretKey} {msg : ShrincsGolf.Message} {book rest : List Nat}
    {buf : List Byte} {v : BitVec 256} {addr : Nat}

open Orchard (header headPrice)
variable {task : Code} {fee : Nat}

def image (task : Code) (book : List Nat) :=
  Emit.assemble (allCode task) (encode (Setup.pages .top++book))

def baseOf (n : Nat) := 16*((2^24-8*(1233+n))/16)

theorem size (book : List Nat) (task : Code) :
    (image task book).data.length=8*(1233+book.length) := by
  rw [image,Emit.assemble,encode_length,List.length_append,Setup.pages_len]
  rfl

theorem addr_of (book : List Nat) (task : Code) :
    dataBase (image task book)=baseOf book.length := by
  rw [dataBase,size];rfl

theorem sizes (a : book.length ≤ 22998)
    (b : 4*(64000+task.length)+8*(1233+book.length) ≤ 2^20) :
    toHash+64 ≤ dataBase (image task book) ∧ (image task book).data.length ≤ 2^24 ∧
    task.length ≤ 261600 ∧ (allCode task).length ≤ 2^18 ∧
    (image task book).byteSize < MAX_PROGRAM_BYTES := by
  have c:=(all_length task)
  have e : (image task book).code.length=(allCode task).length := List.length_map Emit.instruction
  rw [Image.byteSize,e,addr_of,size,baseOf,MAX_PROGRAM_BYTES,toHash]
  omega

/-- The task must supply valid code and its relocated branches, and must meet
the attempt contract for the actual embedded table and the actual cycle fee. -/
theorem machine (a : book.length ≤ 22998)
    (b : 4*(64000+task.length)+8*(1233+book.length) ≤ 2^20)
    (valid : Emit.valid task=true) (checks : gates task.length=true)
    (cost : fee ≤ 1383559801) (run : Attempts (baseOf book.length) book task fee) :
    A156.Bounded.Machine (image task book) := by
  obtain ⟨lo,fit,short,n,sz⟩:=sizes a b
  rw [← addr_of book task] at run
  have sim:=implementation (im:=image task book) rfl lo fit short run cost
  exact sim.machine sz (Emit.faithful (all_valid valid checks) n)

end Boot

end A156.Sign

end

-- ShrincsGolfCandidate.SignerShuttleStep
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack
open Layout (fetch)
open A156.Flow A156.Trace A156.Paid A156.Frozen
open Compress (Parts)
namespace Shuttle

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {src dst endAt : Nat} {nd : Node}

structure Input (s : MachineState) (src dst n : Nat) : Prop where
  fromReg : s.getReg .x22=w src
  toReg : s.getReg .x23=w dst
  amount : s.getReg .x24=w n
  fromLim : src+8*n ≤ 2^24
  toLim : dst+8*n ≤ 2^24
  fromAligned : src%8=0
  toAligned : dst%8=0
  apart : src+8*n ≤ dst ∨ dst+8*n ≤ src

def transfer := many [fetch .x3 .x22 0,store .eight .x23 .x3 0,immediate .ADDI .x22 .x22 8,
  immediate .ADDI .x23 .x23 8,immediate .ADDI .x24 .x24 (-1)]

def finished : Cond := ⟨.eq,.x24,.x0,by decide,by decide⟩
def code := cycle finished (transfer.reserve 7)

theorem transfer_ok (a : Input s src dst (n+1)) : transfer.ok s := by
  change 
    accessValid (s.getReg .x22 + w 0) 8 = true ∧ 
    accessValid (s.getReg .x23 + w 0) 8 = true ∧ True ∧ True ∧ True ∧ True
  simp only [a.fromReg,a.toReg,w_add,Nat.add_zero,true_and,and_true]
  have p:=a.fromLim
  have q:=a.toLim
  exact ⟨access (by omega) a.fromAligned,access (by omega) a.toAligned⟩

theorem transfer_run (h : Hash) (a : Input s src dst (n+1)) :
    Exec h (transfer.reserve 7) s (transfer.next s) 7 0 0 :=
  Pack.exec h (transfer_ok a) (by decide) (by decide)

def Kept (s t : MachineState) :=
  ∀ j : Reg, j≠.x3 → j.toNat<22 ∨ 24<j.toNat → t.getReg j=s.getReg j

theorem transfer_keeps (s : MachineState) : Kept s (transfer.next s) := by
  intro j h e;cases j <;> first | exact absurd e (by decide) | exact absurd h (by decide) | rfl

theorem Kept.clobber (a : Kept s t) : Clobber s t 3 24 := by
  intro i e
  apply a
  · rintro rfl;exact absurd e (by decide)
  · omega

theorem Kept.parts (a : Kept s t) (p : Parts s nd) : Parts t nd :=
  ⟨(a _ (by decide) (by decide)).trans p.lo,
    (a _ (by decide) (by decide)).trans p.mid,(a _ (by decide) (by decide)).trans p.hi⟩

theorem transfer_result (a : Input s src dst (n+1)) :
    let t:=transfer.next s
    Input t (src+8) (dst+8) n ∧ finished.read t = decide (n=0) ∧
      Local s t dst (dst+8) ∧ rd t dst=rd s src := by
  obtain ⟨f,g,m,b,c,u,v,w'⟩:=a
  have cnt : (transfer.next s).getReg .x24=w n := by
    change s.getReg .x24 + signExtend12 (-1)=_
    rw [m,Strip.pred]
  have mem : ∀ i, rd (transfer.next s) i=rd (wr s dst (rd s src)) i := by
    intro i
    change rd (s.setMem (s.getReg .x23 + w 0) (s.getMem (s.getReg .x22 + w 0))) i=_
    rw [f,g,w_add,w_add,Nat.add_zero,Nat.add_zero];rfl
  refine ⟨⟨?_,?_,cnt,by omega,by omega,by omega,by omega,by omega⟩,?_,?_,(mem _).trans rd_here⟩
  · change s.getReg .x22+w 8=_;rw [f,w_add]
  · change s.getReg .x23+w 8=_;rw [g,w_add]
  · change ((transfer.next s).getReg .x24 == (0:Word))=_
    rw [cnt,Field.is_zero (by omega)]
  · intro i hi l
    exact (mem _).trans (Local.write (by omega : dst < 2^64) le_rfl (by omega) i hi l)

end Shuttle

end A156.Sign

end

-- ShrincsGolfCandidate.SignerShuttleLoop
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack
open Layout (fetch)
open A156.Flow A156.Trace A156.Paid A156.Frozen
open Compress (Parts)
namespace Shuttle

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {src dst endAt : Nat} {nd : Node}

structure Result (s t : MachineState) (src dst n : Nat) : Prop where
  reg : Kept s t
  mem : Local s t dst (dst+8*n)
  endDst : t.getReg .x23=w (dst+8*n)
  data : ∀ i, i < n → rd t (dst+8*i)=rd s (src+8*i)

theorem prepend (a : Input s src dst (n+1)) (b : Result (transfer.next s) t (src+8) (dst+8) n) :
    Result s t src dst (n+1) := by
  obtain ⟨_,_,m,d⟩:=transfer_result a
  have p:=a.fromLim
  have q:=a.toLim
  have apart:=a.apart
  have e : dst+8*(n+1)=dst+8+8*n := by omega
  refine ⟨fun j k z=>(b.reg j k z).trans (transfer_keeps s j k z),
    (m.widen le_rfl (by omega)).trans (b.mem.widen (by omega) e.ge),by rw [e];exact b.endDst,?_⟩
  intro i h
  cases i with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero]
    exact (b.mem _ (by omega) (.inl (by omega))).trans d
  | succ i =>
    rw [show dst+8*(i+1)=dst+8+8*i by omega,show src+8*(i+1)=src+8+8*i by omega,b.data i (by omega)]
    exact m _ (by omega) (by omega)

theorem run (h : Hash) (a : Input s src dst n) (pos : 0<n) :
    ∃ t, Exec h code s t (11*n) 0 0 ∧ Result s t src dst n := by
  cases n with
  | zero => omega
  | succ n =>
    induction n generalizing s src dst with
    | zero =>
      obtain ⟨q,e,m,d⟩:=transfer_result a
      have z : finished.read (transfer.next s)=true:=e
      refine ⟨_,(transfer_run h a).last z,transfer_keeps _,m,q.toReg,?_⟩
      intro i l
      rw [show i=0 by omega]
      exact d
    | succ n ih =>
      obtain ⟨q,e,_,_⟩:=transfer_result a
      have z : finished.read (transfer.next s)=false:=e.trans (decide_eq_false (by omega))
      obtain ⟨t,r,p⟩:=ih q (by omega)
      exact ⟨t,(Exec.again (by decide) (transfer_run h a) z r).relax (by omega),prepend a p⟩

theorem Result.coeffs {v : Nat} (r : Result s t src dst 27) (p : Field.Loaded s src v) :
    Field.Loaded t dst v := by
  intro i h
  have q:=p i h
  have f (j : Nat) (b : j < 3) :
      rd t (dst+24*i+8*j)=rd s (src+24*i+8*j) := by
    rw [show dst+24*i+8*j=dst+8*(3*i+j) by omega,
      show src+24*i+8*j=src+8*(3*i+j) by omega]
    exact r.data _ (by omega)
  have l:=f 0 (by decide)
  simp only [Nat.mul_zero,Nat.add_zero] at l
  unfold Field.page Field.read3 at q ⊢
  rw [l,f 1 (by decide),f 2 (by decide)]
  exact q

end Shuttle

end A156.Sign

end

-- ShrincsGolfCandidate.SignerTwinPoint
section
-- SPDX-License-Identifier: Apache-2.0

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
set_option exponentiation.threshold 2048

namespace A156.Sign
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)
open A156.Yukon (log log_map log_query log_pure log_bind)
open Pack A156.Flow A156.Frozen A156.Trace A156.Paid
open A156.Sampling (Position Answer)
open Gather (mv)
open Layout (fetch headerOK as_rd)
open Compress (fromHash toHash lifted firstWord secondWord)
open A156.Sign.Field (pool bank Loaded)
open Compress (Parts)
open A156.VerifyWalk.Terminal (cells)
open Setup (Cell)
open Route (Tape)
open Join (Effect)
open Ladder (ordinaryAt foldAt scratch address Sides)
open Generate (ForEach Seed)
open Canopy (Data Histories Patch edge)
open Setup (slot rowBase)
open Record (bind_plays play_pure)
open Orchard (cache nodeAt Cache Chosen)
namespace Twin

variable {im : Image} {h : Hash} {s t u : MachineState}
  {i j k p q r a b c d n m x y : Nat} {l l' : Code}

variable {key : Key} {level : Layer} {tree lf g v addr cnt fee first last src : Nat}
    {s₀ : MachineState} {pre : Pre} {rows rest : List Row} {row : Row}
    {groups : List (List Row)} {nd : Node} {p₀ : Position} {lg : Log}

structure Point (s : MachineState) (key : Key) (level : Layer) (tree lf : Nat) : Prop where
  seed : Seed s key
  layer : s.getReg .x25=w level.val
  treeReg : s.getReg .x26=w tree
  leaf : s.getReg .x27=w lf
  lim : lf < N level.val

def assign := many [mv .x20 .x25,mv .x21 .x26,shr .x22 .x27 2,
  li .x28 348160,li .x30 405504]

theorem assign_run (h : Hash) (s : MachineState) :
    Exec h (assign.reserve 7) s (assign.next s) 7 0 0 :=
  Pack.exec h ⟨trivial,trivial,trivial,trivial,trivial,trivial⟩ (by decide) (by decide)

theorem assign_clobber (s : MachineState) : Clobber s (assign.next s) 20 30 := by
  intro r e;cases r <;> first | exact absurd e (by decide) | rfl

theorem assigned (a : Point s key level tree lf) :
    let t:=assign.next s
    Generate.Group t key level tree (lf/4) ∧
      t.getReg .x25=w level.val ∧ t.getReg .x26=w tree ∧ t.getReg .x27=w lf ∧
      t.getReg .x28=w pool ∧ t.getReg .x30=w Orchard.keep := by
  have z:=a.lim.trans_le (Orchard.layer_size level).2.1
  have e : (assign.next s).getReg .x20 = (s.getReg .x25 + w 0) ∧
    (assign.next s).getReg .x21 = (s.getReg .x26 + w 0) ∧
    (assign.next s).getReg .x22 = (s.getReg .x27 >>> (2:Nat)) ∧
    (assign.next s).getReg .x28 = w 348160 ∧
    (assign.next s).getReg .x30 = w 405504 :=
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  simp only [a.layer,a.treeReg,a.leaf,Orchard.quarter (by omega : lf < 2^64),w_add,Nat.add_zero] at e
  obtain ⟨r20,r21,r22,r28,r30⟩ := e

  exact ⟨⟨a.seed.copy (fun _ _=>rfl),r20,r21,r22,by omega⟩,a.layer,a.treeReg,a.leaf,r28,r30⟩

def data (level : Layer) (tree lf coeff : Nat) : Data := ⟨level,tree,lf,coeff,pool,Orchard.keep⟩

theorem input (a : Point s key level tree lf) (b : Generate.Built (assign.next s) t v) :
    Canopy.Input t (data level tree lf v) := by
  obtain ⟨_,r25,r26,r27,r28,r30⟩:=assigned a
  have z:=a.lim.trans_le (Orchard.layer_size level).2.1
  refine ⟨⟨(b.reg _ (by decide)).trans r25,(b.reg _ (by decide)).trans r26,
    (b.reg _ (by decide)).trans r27,(b.reg _ (by decide)).trans r28,(b.reg _ (by decide)).trans r30⟩,
    ?_,b.data⟩
  exact ⟨lt_trans z (by decide : 992<4096),show pool+216≤ordinaryAt by decide,
    show pool%8=0 by decide,show scratch≤Orchard.keep by decide,
    show Orchard.keep%8=0 by decide,show Orchard.stop ≤ Heap.start by decide⟩

end Twin

end A156.Sign

end

