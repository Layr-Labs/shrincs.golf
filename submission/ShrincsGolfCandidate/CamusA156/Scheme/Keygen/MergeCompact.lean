-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.PrefixLimit
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkBeforeSteps
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkMerkleGuards
import ShrincsGolfCandidate.CamusA156.Scheme.Keygen.PolyChain
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkRanksPrepare
import ShrincsGolfCandidate.CamusA156.Scheme.Clock.LocalUnrank
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkEntry
import ShrincsGolfCandidate.CamusA156.Scheme.Verify.WalkRingOffsets
import ShrincsGolfCandidate.Upstream.VerifyTerminalBase
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OraclePlan
import ShrincsGolfCandidate.Upstream.Rv64Machine
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1700000
set_option maxRecDepth 36000
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon A156.Paid A156.Trace
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local A156.Cached A156.KeyExit OracleComp
attribute [local irreducible] keygenImage scanImage verifyImage Riscv.execute A156.Port.reference A156.Trace.play
open A156.KeyPrefix
variable {s t : MachineState} {m : ShrincsGolf.Message} {pk : PublicKey}
  {sig : Bytes 2737} {r : BitVec 97}
theorem digest_match (salt : SaltWords s r) (msg : Data.Stored s 48 m) :
  hashInput (digestState s)=Flow.hashMsg r m:=by
 obtain ⟨_,_,_,_,a,b,_⟩:=digest_regs s
 unfold hashInput
 rw [a,b]
 change (⟨0,readBuffer (digestState s) (word 0xfbc410).toNat (8*8)⟩ : Query) =
  ⟨0,digestBytes r m⟩
 exact Sigma.ext rfl (heq_of_eq (aligned_read (digestState s) (word 0xfbc410)
  8 (digestBytes r m) (by decide) (by decide) (digest_cells salt msg)))
def afterDigest (s : MachineState) (z : BitVec 256):=writeHash (digestState s) z
theorem digest_call (h : Hash) (pc : s.pc=0x10b4)
  (sp : s.getReg .x2=word 0xfbc250)
  (salt : SaltWords s r) (msg : Data.Stored s 48 m) :
  let q:=Flow.hashMsg r m
  Walk verifyImage h s (afterDigest s (h q)) [(q,h q)] 104 233 1:=by
 obtain ⟨path,ec⟩:=digest_body s pc sp
 have h0:=(digest_regs s).2.2.2.1
 have one:=Walk.hash (h:=h) (s:=digestState s) ec h0 (digest_admissible s) (digest_match salt msg)
 exact (Walk.ordinary path).trans one
structure AnswerWords (s : MachineState) (z : BitVec 256) : Prop where
 w0 : s.getMem (word 0xfbc3f0) = z.extractLsb' 0 64
 w1 : s.getMem (word 0xfbc3f8) = z.extractLsb' 64 64
 w2 : s.getMem (word 0xfbc400) = z.extractLsb' 128 64
 w3 : s.getMem (word 0xfbc408) = z.extractLsb' 192 64
theorem answer_words (s : MachineState) (z : BitVec 256) :
  AnswerWords (afterDigest s z) z:=by
 obtain ⟨h0,h1,h2,h3⟩:=writeHash_getMem_words (digestState s) z
 exact ⟨h0,h1,h2,h3⟩
theorem after_protect (s : MachineState) (z : BitVec 256) :
  Entry.Outside 0xfbc3f0 0xfbc450 s (afterDigest s z):=by
 intro a ha
 have equality : (afterDigest s z).getMem a=(digestState s).getMem a:=by
  apply writeHash_getMem_ne
  all_goals
   rw [(digest_regs s).2.2.2.2.2.2]
   intro e
   subst a
   exact (by decide : ¬ _) ha
 exact equality.trans (digest_protect s a (by omega))
structure AnswerFrame (s : MachineState) (m : ShrincsGolf.Message)
  (pk : PublicKey) (sig : Bytes 2737) (z : BitVec 256) : Prop where
 pc : s.pc=0x1254
 sp : s.getReg .x2=word 0xfbc250
 s0 : s.getReg .x8=word 0xfbc450
 kept : Entry.Kept s m pk sig
 words : AnswerWords s z
theorem after_frame (x8 : s.getReg .x8=word 0xfbc450) (live : Entry.Kept s m pk sig)
  (z : BitVec 256) : AnswerFrame (afterDigest s z) m pk sig z :=
 ⟨rfl,rfl,x8,live.keep (after_protect s z) (by decide) (by decide),answer_words s z⟩
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.KeyExit
variable {s : MachineState} {d : Draw} {x : Node} {i : Nat}
theorem bg_zero (d : Draw) : bg (pos d) 0 0=pos d:=by
 unfold bg pos
 rw [Nat.mod_eq_of_lt (positionWord_lt_40 d.pos)]
 simp
theorem primary_header (h : Live s d i x) (hi : i < 15) :
  (issued s).getMem src=word (hdr 0 8 0 (here d) 1 i (A156.Flow.hi [x])):=by
 change s.getReg .x18 ||| (s.getReg .x8 <<< (40:Nat))=_
 rw [h.hdr,h.cells.hi,head_mask (here d) 1 i x (ringSite_lt _ _) (by decide) (by omega)]
theorem primary_query (h : Live s d i x) (hi : i < 15) : hashInput (issued s)=askA d i x:=by
 apply words_request (k:=8) (l:=0) (t:=bg (pos d) 0 0) (i:=here d) (j:=1) (n:=i)
     (xs:=[x]) (by decide) (show 1 ≤ 3 by decide) rfl rfl
 intro u hu
 rw [bg_zero]
 interval_cases u
 · exact primary_header h hi
 · exact h.common.tree
 · exact h.cells.lo
 · exact h.cells.mid
 · exact h.common.tail4
 · exact h.common.tail5
 · exact h.common.tail6
 · exact h.common.tail7
theorem primary_admissible (s : MachineState) : hashArgumentsValid (issued s)=true:=by
 have a : (issued s).getReg .x10=src:=rfl
 have b : (issued s).getReg .x11=64:=rfl
 have c : (issued s).getReg .x12=dst:=rfl
 rw [hashArgumentsValid,a,b,c]
 decide +kernel
def replied (s : MachineState) (a : A156.Sampling.Answer):=writeHash (issued s) a
theorem primary_call (h : Live s d i x) (hi : i < 15) (oracle : Hash) :
  let q:=askA d i x
  Walk verifyImage oracle s (replied s (oracle q)) [(q,oracle q)] 13 142 1:=by
 obtain ⟨path,ec⟩:=issue_steps h.pc h.common.fix
 have hash:=Walk.hash (h:=oracle) ec h.mode (primary_admissible s) (primary_query h hi)
 exact (Walk.ordinary path).trans hash
end A156.VerifyWalk.Terminal
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.KeyExit
variable {s : MachineState} {d : Draw} {x : Node} {i : Nat}
def posted (s : MachineState) (a : A156.Sampling.Answer):=received (replied s a)
theorem posted_writes (s : MachineState) (a : A156.Sampling.Answer) : Writing s (posted s a):=by
 intro k _ out
 have ne : (replied s a).getMem k=(issued s).getMem k:=by
  have dst_eq : (issued s).getReg .x12=dst:=rfl
  apply A156.KeyPrefix.writeHash_getMem_ne
  all_goals rw [dst_eq]; intro he; rw [he] at out; revert out; decide
 exact ne.trans (issue_mem _ k (by omega))
theorem posted_common (h : Stable s d) (a : A156.Sampling.Answer) : Stable (posted s a) d:=by
 exact ⟨⟨rfl,rfl,rfl⟩,h.five,h.four,h.low,h.site,h.matchWord,h.stride,h.mask,h.owner,h.digit,
  h.magic,h.spill,h.tree,h.tail4,h.tail5,h.tail6,h.tail7⟩
def reduced (z c r : Word):=z - (rv64_mulhu (z >>> (0:Nat)) c >>> (7:Nat)) * r
theorem posted_cells (h : Live s d i x) (a : A156.Sampling.Answer) : Triple (posted s a) (project 121 a):=by
 have ⟨m0,m1,m2,_⟩:=writeHash_getMem_words (issued s) a
 change (replied s a).getMem dst=_ at m0
 change (replied s a).getMem (dst + 8)=_ at m1
 change (replied s a).getMem (dst + 16)=_ at m2
 have ⟨low,mid,top⟩:=project121 a
 constructor
 · exact m0.trans low
 · change ((replied s a).getMem (dst + 8) &&& s.getReg .x14) |||
     (reduced ((replied s a).getMem (dst + 16)) (s.getReg .x29) (s.getReg .x19) <<< (57:Nat))=_
   rw [m1,m2,h.common.low,h.magic,h.radix,residue_mask]
   exact mid
 · change reduced ((replied s a).getMem (dst + 16)) (s.getReg .x29) (s.getReg .x19) >>> (7:Nat)=_
   rw [m2,h.magic,h.radix]
   exact top
end A156.VerifyWalk.Terminal
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.KeyExit
variable {s : MachineState} {d : Draw} {x : Node} {i : Nat}
theorem posted_test (h : Live s d i x) (hi : i<15) (a : A156.Sampling.Answer) :
  let u:=posted s a
  Steps verifyImage (replied s a) 16 22 (u.setPC (if i+1=15 then 0x1cbc else 0x1c48)):=by
 have post:=posted_common h.common a
 have ctr : (posted s a).getReg .x10=word (i+1):=by
  change s.getReg .x15 &&& s.getReg .x28=_
  rw [h.next,h.common.mask,counter_mask _ hi]
 exact (recv_steps (s:=replied s a) rfl ⟨rfl,rfl,rfl⟩).trans
  (repeat_test rfl post.four _ hi ctr)
theorem posted_loop (h : Live s d i x) (a : A156.Sampling.Answer) :
   Live ((posted s a).setPC 0x1c48) d (i+1) (project 121 a):=by
 refine ⟨rfl,(posted_common h.common a).pc_only _,(posted_cells h a).pc_only _,h.mode,?_,?_,
   h.radix,h.magic⟩
 · change s.getReg .x15 + 1#64=_
   rw [h.next]
   exact word_add (i+1) 1
 · change s.getReg .x18 + s.getReg .x23=_
   rw [h.hdr,h.common.stride,head_increment]
theorem after_move (h : Stable s d) (t : Triple s x) : Done (moved s) d x:=by
 exact ⟨rfl,⟨⟨rfl,rfl,rfl⟩,h.five,h.four,h.low,h.site,h.matchWord,h.stride,h.mask,h.owner,h.digit,
  h.magic,h.spill,h.tree,h.tail4,h.tail5,h.tail6,h.tail7⟩,⟨t.lo,t.mid,t.hi⟩,h.digit⟩
theorem first_more (oracle : Hash) (h : Live s d i x) (hi : i+1<15) :
   let q:=askA d i x
   ∃ t,Walk verifyImage oracle s t [(q,oracle q)] 29 164 1∧Writing s t ∧
      Live t d (i+1) (project 121 (oracle q)):=by
 let a:=oracle (askA d i x)
 have back:=posted_test h (by omega) a
 dsimp only at back
 rw [if_neg hi.ne] at back
 exact ⟨_,(primary_call h (by omega) oracle).trans (.ordinary back),
   fun addr diff out=>posted_writes s a addr diff out,posted_loop h a⟩
theorem first_last (oracle : Hash) (h : Live s d i x) (hi : i+1=15) :
   let q:=askA d i x
   ∃ t,Walk verifyImage oracle s t [(q,oracle q)] 30 165 1∧Writing s t ∧
      Done t d (project 121 (oracle q)):=by
 let a:=oracle (askA d i x)
 have back:=posted_test h (by omega) a
 dsimp only at back
 rw [if_pos hi] at back
 have common:=(posted_common h.common a).pc_only 0x1cbc
 have endpath:=back.trans (last_steps rfl common.fix)
 exact ⟨_,(primary_call h (by omega) oracle).trans (.ordinary endpath),
   fun addr diff out=>posted_writes s a addr diff out,
   after_move common ((posted_cells h a).pc_only _)⟩
end A156.VerifyWalk.Terminal
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.KeyExit A156.Trace
theorem iterate_call (h : Hash) (mk : Nat→ Node→ A156.Window.Query)
   (L : MachineState→ Nat→ Node→ Prop) (D : MachineState→ Node→ Prop)
   (steps cost extra : Nat)
   (more : ∀ {s i x},L s i x→ i+1<15→
     let q:=mk i x
     ∃ t,Walk verifyImage h s t [(q,h q)] steps cost 1∧Writing s t ∧
       L t (i+1) (project 121 (h q)))
   (last : ∀ {s i x},L s i x→ i+1=15→
     let q:=mk i x
     ∃ t,Walk verifyImage h s t [(q,h q)] (steps+extra) (cost+extra) 1∧Writing s t ∧
       D t (project 121 (h q)))
   (n i : Nat) (x : Node) (s : MachineState) (hs : L s i x) (len : i+(n+1)=15) :
   let job:=play h (chain mk (n+1) i x)
   ∃ t,Walk verifyImage h s t job.1 (steps*(n+1)+extra) (cost*(n+1)+extra) (n+1) ∧
     Writing s t∧D t job.2:=by
 induction n generalizing i x s with
 | zero =>
   rw [Nat.zero_add,Nat.mul_one,Nat.mul_one,chain,play,chain,play]
   exact last hs len
 | succ n ih =>
   obtain ⟨u,a,b,c⟩:=more hs (by omega)
   obtain ⟨t,e,f,g⟩:=ih _ _ _ c (by omega)
   rw [chain,play]
   refine ⟨t,?_,b.trans f,g⟩
   · have aux (k : Nat) : k * (n+1+1)+extra=k + (k*(n+1)+extra):=by
       rw [Nat.mul_succ k (n+1),Nat.add_comm (k*(n+1)),Nat.add_assoc]
     have path:=a.trans e
     rw [← aux steps,← aux cost,Nat.add_comm 1 (n+1)] at path
     rw [List.singleton_append] at path
     exact path
end A156.VerifyWalk.Terminal
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon A156.Paid A156.Trace
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local A156.Cached A156.KeyExit OracleComp
attribute [local irreducible] keygenImage scanImage verifyImage Riscv.execute A156.Port.reference A156.Trace.play
open A156.LinkedDecode A156.CodecMachine A156.Clock.Local.Layer
abbrev Wire (v : Codec.CodecValue) (s : MachineState) :=
 MemWire s (toWireABI v)
abbrev Decoder:=DecodePath Wire
def WithData (v : Codec.CodecValue) (s : MachineState):=Wire v s∧StaticData s
variable {s t : MachineState} {v : Codec.CodecValue}
theorem salt_from_wire (wire : Wire v s) : SaltWords s (BitVec.ofFin v.salt):=by
 constructor
 · erw [wire.salt0]
   apply BitVec.eq_of_toNat_eq
   rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
   change v.salt.val % 2^64 % 2^64=(v.salt.val / 2^0) % 2^64
   rw [Nat.mod_mod,Nat.pow_zero,Nat.div_one]
 · erw [wire.salt1]
   apply BitVec.eq_of_toNat_eq
   rw [BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
   rfl
theorem wire_keep (wire : Wire v s) (out : Entry.Outside 0xfbc3f0 0xfbc450 s t) :
   Wire v t:=by
 constructor
 · exact (out _ (.inr (by decide))).trans wire.salt0
 · exact (out _ (.inr (by decide))).trans wire.salt1
 · intro k
   rw [out]
   · exact wire.chainLo k
   · right; rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega
 · intro k
   rw [out]
   · exact wire.chainHi k
   · right; rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega
 · intro k
   rw [out]
   · exact wire.chainTop k
   · right; rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega
 · intro k
   rw [out]
   · exact wire.stream k
   · right; rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega
 · intro k
   rw [Outside.getByte (by decide) (by decide) out]
   · exact wire.matched k
   · right; rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega
 · intro k
   rw [Outside.getByte (by decide) (by decide) out]
   · exact wire.nonce k
   · right; rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega
 · intro k
   rw [out]
   · exact wire.quotLo k
   · right; rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega
 · intro k
   rw [out]
   · exact wire.quotHi k
   · right; rw [Alternative2739.A156.LinkedDecode.word_toNat (by omega)]; omega
theorem data_keep (p : WithData v s) (out : Entry.Outside 0xfbc3f0 0xfbc450 s t) :
  WithData v t:=⟨wire_keep p.1 out,static_frame p.2 out⟩
theorem decoder_data (d : Decoder) : DecodePath WithData:=by
 intro m pk sig
 obtain ⟨st,n,c,path,pc,sp,decoded⟩:=d m pk sig
 refine ⟨st,n,c,path,pc,sp,?_⟩
 cases hv : Codec.decode sig with
 | none =>
  rw [hv] at decoded
  exact decoded
 | some v =>
  rw [hv] at decoded
  obtain ⟨flag,s0,keep,wire⟩:=decoded
  exact ⟨flag,s0,keep,wire,data_return keygenImage scanImage m pk sig path⟩
theorem verified_of_paths (d : Decoder) (ok : GoodPath WithData) :
  Assembly.VerifySimulation :=
 discharge scan_reads (split_parser (Payload:=WithData)
  (fun _ _ _ cur eq=>data_keep cur (fun a _=>congrFun eq a)) (decoder_data d) ok)
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Yukon A156.Paid A156.Trace
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Clock.Local A156.Cached A156.KeyExit OracleComp
attribute [local irreducible] keygenImage scanImage verifyImage Riscv.execute A156.Port.reference A156.Trace.play
open A156.Clock.Local.Layer
attribute [local irreducible] A156.Frozen.verifier Flow.verify
def digestQuery (m : ShrincsGolf.Message) (v : Codec.CodecValue) : Query :=
 Flow.hashMsg (BitVec.ofFin v.salt) m
def afterAccepted (pk : PublicKey) (v : Codec.CodecValue) (h : Hash) (z : BitVec 256) : Reply :=
 let path := Flow.paths Frozen.verifier pk v (Sampling.readDraw z)
   (Flow.joinAt v .top (Flow.carry z).val)
 let out:=play h path
 (out.1,Port.verdict out.2)
def afterReply (pk : PublicKey) (v : Codec.CodecValue) (h : Hash) (z : BitVec 256) : Reply :=
 if Flow.validTop v z then afterAccepted pk v h z else ([],none)
theorem first_reference (h : Hash) (m : ShrincsGolf.Message) (pk : PublicKey)
   (sig : Bytes 2737) (v : Codec.CodecValue) (decoded : Codec.decode sig=some v) :
   let q:=digestQuery m v
   play h (Port.reference (.verify m pk sig)) =
     prepend [(q,h q)] (afterReply pk v h (h q)):=by
 rw [Port.verify_run,Flow.verify,decoded,Flow.check,play]
 dsimp only [afterReply,digestQuery]
 split
 · rfl
 · rw [play]; rfl
def AfterFirst : Prop :=
 ∀ m pk sig v,Codec.decode sig=some v→ ∀ (h : Hash) z,h (digestQuery m v)=z→
  ∀ s,AnswerFrame s m pk sig z→ WithData v s→ Settles h s (afterReply pk v h z)
theorem consume_answer (post : AfterFirst) : GoodPath WithData:=by
 intro m pk sig v hv s pc sp x8 live p h
 let q:=digestQuery m v
 have walk : Walk verifyImage h s (afterDigest s (h q)) [(q,h q)] 104 233 1 :=
  digest_call h pc sp (salt_from_wire p.1) live.message
 have rows:=after_frame x8 live (h q)
 have suffix:=post m pk sig v hv h (h q) rfl _ rows (data_keep p (after_protect s _))
 have pre:=before_walk walk suffix
 obtain ⟨n,agree⟩:=pre
 exact ⟨n,fun f=>(agree f).trans (first_reference h m pk sig v hv).symm⟩
theorem verified (decoder : Decoder) (post : AfterFirst) : Assembly.VerifySimulation :=
 verified_of_paths decoder (consume_answer post)
theorem cost (decoder : Decoder) (post : AfterFirst) :
  (Assembly.candidate scanImage).VerificationCycles 547400 ∧
  (Assembly.candidate scanImage).VerificationCompressionLimit :=
 scan_cost (verified decoder post)
end A156.VerifyWalk
end
section
namespace A156.VerifyWalk.Terminal
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 A156.Images A156.Clock.Local
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open A156.Digest A156.Sampling A156.KG.Chain
attribute [local irreducible] verifyImage
open A156.VerifyWalk.Paths A156.Fts A156.Flow A156.Paid
open A156.KeyExit A156.Trace
variable {s : MachineState} {d : Draw} {x : Node}
def firstSteps (u : Nat):=if u=0 then 19 else 29+(29*u+1)
def firstCost (u : Nat):=if u=0 then 19 else 29+(164*u+1)
def first (d : Draw) (x : Node):=chain (askA d) (termDigit1 d+1) (14-termDigit1 d) x
theorem first_execution (h : Hash) (a : Source s d x) :
  let u:=termDigit1 d+1
  let job:=play h (first d x)
  ∃ t,Walk verifyImage h s t job.1 (firstSteps u) (firstCost u) u ∧
   Writing s t∧Done t d job.2:=by
 obtain ⟨r,path,out,start⟩:=prepare_pos a
 have bound:=termDigit1_le d
 obtain ⟨t,go,w,finish⟩:=iterate_call h (askA d) (fun t=>Live t d) (fun t=>Done t d)
   29 164 1 (first_more h) (first_last h) (termDigit1 d) _ x r start (by omega)
 refine ⟨t,?_,out.trans w,finish⟩
 simpa only [first,firstSteps,firstCost,Nat.succ_ne_zero,↓reduceIte,List.nil_append,Nat.zero_add]
   using (Walk.ordinary path).trans go
end A156.VerifyWalk.Terminal
end
