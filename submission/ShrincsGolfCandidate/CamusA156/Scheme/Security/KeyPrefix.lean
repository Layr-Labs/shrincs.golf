-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Scheme.Security.OraclePlan
import ShrincsGolfCandidate.CamusA156.Scheme.Security.KeyBasis
import ShrincsGolfCandidate.CamusA156.Scheme.Images.Keygen
import ShrincsGolfCandidate.CamusA156.Scheme.Images.Verify
import ShrincsGolfCandidate.Upstream.Rv64Machine
import ShrincsGolfCandidate.CamusA156.Scheme.Security.ControlSuccs
import ShrincsGolfCandidate.CamusText.MathBlocks
set_option autoImplicit false
set_option exponentiation.threshold 22000
set_option maxHeartbeats 16000000
set_option maxRecDepth 35000
section
namespace A156.Images
open A156.Yukon A156.Port ShrincsGolf OracleComp A156.Trace
attribute [local irreducible] keygenImage verifyImage A156.Port.reference A156.Trace.play
def solo (im : Riscv.Image) : Implementation:=⟨layout,fun _=>im⟩
def Agrees (im : Riscv.Image) (r : Request) :=
 ∀ h : Hash,(Yukon.log h (machineRun (solo im) r),
  (evalWithAnswerFn h (machineRun (solo im) r)).output.map (returned r)) =
  play h (reference r)
def Fast (im : Riscv.Image) (r : Request) : Prop :=
 ∀ h : Hash,(evalWithAnswerFn h (machineRun (solo im) r)).cycles < CYCLE_LIMIT
structure Obligations (k s v : Riscv.Image) : Prop where
 kg : ∀ sk,Agrees k (.keygen sk)
 sg : ∀ sk msg,Agrees s (.sign sk msg)
 vr : ∀ msg pk sig,Agrees v (.verify msg pk sig)
 kgTime : ∀ sk,Fast k (.keygen sk)
 sgTime : ∀ sk msg,Fast s (.sign sk msg)
 vrTime : ∀ h msg pk sig,nonHash (Yukon.check (solo v) h msg pk sig) ≤ 257230
variable {k s v : Riscv.Image}
theorem match_all (f : Obligations k s v) : Matches (impl k s v):=by
 intro h r
 cases r with
 | keygen sk=>exact f.kg sk h
 | sign sk m=>exact f.sg sk m h
 | verify m pk sig=>exact f.vr m pk sig h
end A156.Images
end
section
namespace A156.KeyPrefix
open A156.Images A156.Yukon ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
attribute [local irreducible] keygenImage
def start (sk : SecretKey):=initialState (submitted (solo keygenImage)) .keygen sk
theorem start_pc (sk : SecretKey) : (start sk).pc=4096:=by
 simp only [start,initialState,inputBuffers,List.foldl_cons,List.foldl_nil,MachineState.pc_setReg,
  MachineState.pc_writeBytesAsWords]
 rfl
theorem data_size : keygenImage.data.length=72:=by
 unfold keygenImage unpack
 rw [fields_length]
 decide +kernel
theorem start_sp (sk : SecretKey) : (start sk).getReg .x2=sp:=by
 change (MachineState.setReg _ .x2 (BitVec.ofNat 64 (dataBase keygenImage))).getReg .x2=sp
 unfold dataBase
 rw [data_size]
 rfl
theorem set_same (s : MachineState) (r : Reg) (v : Word) (ok : r ≠ .x0)
   (eq : s.getReg r=v) : s.setReg r v=s:=by
 subst v
 rw [setReg_of_ne _ _ ok]
 apply MachineState.ext' <;> try rfl
 funext i
 change (if i=r then s.getReg r else s.regs i)=s.regs i
 split
 · subst i
   cases r <;> first | contradiction | rfl
 · rfl
theorem begin_eq (s : MachineState) (pc : s.pc=4096) (ptr : s.getReg .x2=sp) :
  beginAt.toState s 4096=s:=by
 rw [← pc]
 unfold beginAt
 rw [← SymState.toState_setReg,SymState.init_toState]
 exact set_same _ _ _ (by decide) ptr
theorem run (s : MachineState) (pc : s.pc=4096) (ptr : s.getReg .x2=sp) :
   Steps keygenImage s 115 115 (prf0.res.toState s) ∧
   fetch keygenImage (prf0.res.toState s)=some (.base .ECALL):=by
 have b0:=symRunAux_sound {} keygenImage s _ _ _ _ _ enter
   (at_cut _ _ (by decide) (by decide) (by decide))
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 have b1:=symRunAux_sound {} keygenImage s _ _ _ _ _ main
   (at_cut _ _ (by decide) (by decide) (by decide))
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 have b2:=symRunAux_sound {} keygenImage s _ _ _ _ _ retain
   (at_cut _ _ (by decide) (by decide) (by decide))
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 have b3:=symRunAux_sound {} keygenImage s _ _ _ _ _ prf0
   (at_cut _ _ (by decide) (by decide) (by decide))
   (by change ∀ o ∈ ([] : List Oblig),o.holds s; simp)
 rw [begin_eq s pc ptr] at b0
 exact ⟨((b0.1.trans b1.1).trans b2.1).trans b3.1,b3.2.2 rfl⟩
end A156.KeyPrefix
end
section
namespace A156.KeyPrefix
open A156.Images A156.Yukon ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.KeyBytes
attribute [local irreducible] keygenImage
theorem load (s : MachineState) (sk : SecretKey) (i : Nat) (hi : i < 4) :
  (s.writeBytesAsWords 0 (bytes sk)).getMem (BitVec.ofNat 64 (8*i)) =
   sk.extractLsb' (64*i) 64 := by
 have h:=getMem_of_getByte (n:=32) (s.writeBytesAsWords 0 (bytes sk)) 0 sk
  (by decide) (by decide)
  (getByte_writeBytesAsWords_bytes (n:=32) s 0 sk (by decide) (by decide)) i (by omega)
 simpa using h
theorem start_word (sk : SecretKey) (i : Nat) (hi : i < 4) :
  (start sk).getMem (BitVec.ofNat 64 (8*i)) = sk.extractLsb' (64*i) 64 := by
 simp only [start,initialState,inputBuffers,List.foldl_cons,List.foldl_nil,MachineState.getMem_setReg]
 exact load _ sk i hi
theorem aligned_read (s : MachineState) (base : Word) (n : Nat) (v : Bytes (8*n))
   (al : base.toNat % 8=0) (bound : base.toNat+8*n < 2^64)
   (words : ∀ i < n,s.getMem (base + BitVec.ofNat 64 (8*i)) =
     v.extractLsb' (64*i) 64) : readBuffer s base.toNat (8*n) = v := by
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 rw [readBuffer_getLsbD s _ _ _ hi]
 have hp : i/8=8*(i/64)+(i/8)%8:=by omega
 rw [hp,getByte_aligned_eq s base al (i/64) ((i/8)%8) (by omega) (by omega),
   words (i/64) (by omega),extractByte_getLsbD,BitVec.getLsbD_extractLsb']
 have hidx : 64*(i/64) + ((i/8)%8*8+i%8)=i:=by omega
 simp only [show i%8 < 8 by omega, show (i/8)%8*8+i%8 < 64 by omega,
   decide_true,Bool.true_and,hidx]
def header (j : Nat) : Word:=BitVec.ofNat 64 (Flow.hdr 1 0 3 0 j 0 0)
def keyWord (sk : SecretKey) (j : Nat) : Nat→ Word
 | 0=>header j
 | 2 => sk.extractLsb' 128 64
 | 3 => sk.extractLsb' 192 64
 | _=>BitVec.ofNat 64 0
theorem pack (p : BitVec 128) (a : Nat) (ha : a < 2^64) :
   BitVec.ofNat 512 (a+p.toNat*2^128) =
     (p ++ (0#64 ++ BitVec.ofNat 64 a)).setWidth 512:=by
 apply BitVec.eq_of_toNat_eq
 rw [BitVec.toNat_ofNat,BitVec.toNat_setWidth]
 apply congrArg (fun n=>n % 2^512)
 rw [BitVec.toNat_append,BitVec.toNat_append]
 change a+p.toNat*2^128=p.toNat <<< 128 ||| ((0 <<< 64) ||| (a % 2^64))
 rw [Nat.zero_shiftLeft,Nat.zero_or,Nat.mod_eq_of_lt ha]
 exact (Nat.add_comm _ _).trans <| (congrArg (· + a)
   (Nat.shiftLeft_eq p.toNat 128).symm).trans
     (Nat.shiftLeft_add_eq_or_of_lt (lt_trans ha (by decide : 2^64 < 2^128)) _)
def plain (sk : SecretKey) (j : Nat) :=
 (Flow.seedOf sk ++ (0#64 ++ header j)).setWidth 512
def asQuery (v : BitVec 512) : Query:=⟨0,v⟩
theorem encoded (sk : SecretKey) (j : Nat) :
  Flow.groupKey (Flow.seedOf sk) 3 0 0 j=asQuery (plain sk j):=by
 have hh : Flow.hdr 1 0 3 0 j 0 0 < 2^64:=by unfold Flow.hdr; omega
 have h0 : Flow.hdr 1 0 3 0 j 0 0 + 0%2^64*2^64=Flow.hdr 1 0 3 0 j 0 0:=by
  simp
 exact (congrArg (fun a=>Flow.one (a + (Flow.seedOf sk).toNat*2^128)) h0).trans
  (congrArg asQuery (pack _ _ hh))
theorem key_extract (sk : SecretKey) (j k : Nat) (hk : k < 8) :
   (plain sk j).extractLsb' (64*k) 64 = keyWord sk j k := by
 unfold plain
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,BitVec.getLsbD_append]
 interval_cases k <;> simp only [keyWord,Flow.seedOf,BitVec.getLsbD_extractLsb',
   BitVec.getLsbD_append,hi,decide_true,Bool.true_and]
 all_goals first | rfl | (simp (disch:=omega) [BitVec.getLsbD_of_ge])
 · simp [hi,show i < 512 by omega,show i < 128 by omega]
 · omega
 · simp [show 128+i < 512 by omega,show i < 128 by omega]
 · simp [show 192+i < 512 by omega,show ¬192+i < 128 by omega,
     show 192+i-128 < 128 by omega]
def input : Word:=16776680
def dest (j : Nat) : Word:=BitVec.ofNat 64 (16776120 + j*32)
theorem query (s : MachineState) (sk : SecretKey) (j : Nat)
   (src : s.getReg .x10=input) (len : s.getReg .x11=64)
   (h : ∀ i < 8,s.getMem (input + BitVec.ofNat 64 (8*i))=keyWord sk j i) :
   hashInput s=Flow.groupKey (Flow.seedOf sk) 3 0 0 j:=by
 unfold hashInput
 rw [src,len,encoded]
 refine Sigma.ext rfl (heq_of_eq ?_)
 exact aligned_read s input 8 _ (by decide) (by decide)
   (fun i hi=>(h i hi).trans (key_extract sk j i hi).symm)
end A156.KeyPrefix
end
section
namespace A156.KeyPrefix
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
attribute [local irreducible] keygenImage
def repack (x : Word) :=
 let b:=fun j=>(extractByte x j).zeroExtend 64
 (((((b 1 <<< (8 : Nat)) ||| b 0) ||| ((b 2 <<< (16 : Nat)) ||| (b 3 <<< (24 : Nat)))) |||
    (((b 4 <<< (32 : Nat)) ||| (b 5 <<< (40 : Nat))) ||| (b 6 <<< (48 : Nat)))) |||
    (b 7 <<< (56 : Nat)))
theorem repacked (x : Word) : repack x=x:=by
 let bs:=(List.range 8).map (extractByte x)
 have h : repack x=bytesToWordLE bs:=by
   dsimp only [repack,bytesToWordLE]
   rw [BitVec.or_comm ((extractByte x 1).zeroExtend 64 <<< (8 : Nat)) _]
   simp only [BitVec.or_assoc]
   rfl
 rw [h]
 apply BitVec.eq_of_getLsbD_eq
 intro i hi
 have hj : i/8 < 8:=by omega
 have hc:=A156.KeyBytes.extractByte_bytesToWordLE bs (i/8) hj
 have hx : bs[i/8]?.getD 0=extractByte x (i/8):=by
   simp [bs,hj]
 rw [hx] at hc
 have hv:=congrArg (fun y=>BitVec.getLsbD y (i%8)) hc
 simpa only [A156.KeyBytes.extractByte_getLsbD,show i%8 < 8 by omega,decide_true,
   Bool.true_and,show i/8*8+i%8=i by omega] using hv
def fstState (sk : SecretKey):=prf0.res.toState (start sk)
theorem first_words (sk : SecretKey) :
   ∀ i < 8,(fstState sk).getMem (input + BitVec.ofNat 64 (8*i))=keyWord sk 0 i:=by
 intro i hi
 interval_cases i <;> first | rfl | skip
 · change repack ((start sk).getMem (BitVec.ofNat 64 (8*2)))=_
   rw [repacked,start_word sk 2 (by decide)]
   rfl
 · change repack ((start sk).getMem (BitVec.ofNat 64 (8*3)))=_
   rw [repacked,start_word sk 3 (by decide)]
   rfl
structure Ready (sk : SecretKey) (j : Nat) (s : MachineState) : Prop where
 ec : fetch keygenImage s=some (.base .ECALL)
 req : s.getReg .x5=0
 valid : hashArgumentsValid s=true
 input_eq : hashInput s=Flow.groupKey (Flow.seedOf sk) 3 0 0 j
theorem allowed (s : MachineState) (j : Nat) (hj : j < 5)
  (src : s.getReg .x10=input) (len : s.getReg .x11=64) (out : s.getReg .x12=dest j) :
  hashArgumentsValid s=true:=by
 unfold hashArgumentsValid
 rw [src,len,out]
 interval_cases j <;> decide +kernel
theorem first_ready (sk : SecretKey) : Ready sk 0 (fstState sk) :=
 ⟨(run _ (start_pc sk) (start_sp sk)).2, rfl, allowed _ 0 (by decide) rfl rfl rfl,
   query _ sk 0 rfl rfl (first_words sk)⟩
end A156.KeyPrefix
end
section
set_option Elab.async false
namespace A156.KeyPrefix
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
def Protected (x : Word):=x.toNat < 16776120∨16776688 ≤ x.toNat
def Keeps (s t : MachineState) := ∀ x,Protected x→ t.getMem x=s.getMem x
theorem Keeps.trans {s t u : MachineState} (a : Keeps s t) (b : Keeps t u) :
    Keeps s u:=fun x hx=>(b x hx).trans (a x hx)
theorem Protected.notHeader {x : Word} (hx : Protected x) : x ≠ input:=by
  intro eq
  subst x
  exact (by decide : ¬ ((16776680 : Nat) < 16776120∨16776688 ≤ 16776680)) hx
theorem getMem_writeWords_ne (s : MachineState) (base : Word) (ws : List Word) (a : Word)
   (h : ∀ i < ws.length,a ≠ base + BitVec.ofNat 64 (8 * i)) :
   (s.writeWords base ws).getMem a=s.getMem a:=by
 induction ws generalizing s base with
 | nil=>rfl
 | cons w ws ih =>
   simp only [MachineState.writeWords]
   rw [ih]
   · exact MachineState.getMem_setMem_ne (by simpa using h 0 (by simp))
   · intro i hi
     have hne:=h (i + 1) (by simp; omega)
     intro heq; apply hne
     rw [heq,BitVec.add_assoc]; congr 1
     apply BitVec.eq_of_toNat_eq
     simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
     have h8 : (8 : Word).toNat=8:=rfl; rw [h8]; omega
theorem writeHash_getMem_ne (s : MachineState) (ans : BitVec 256) (a : Word)
   (h0 : a ≠ s.getReg .x12) (h1 : a ≠ s.getReg .x12 + 8#64)
   (h2 : a ≠ s.getReg .x12 + 16#64) (h3 : a ≠ s.getReg .x12 + 24#64) :
   (writeHash s ans).getMem a=s.getMem a:=by
 unfold writeHash; rw [MachineState.getMem_setPC]
 apply getMem_writeWords_ne; intro i hi
 simp only [List.length_cons,List.length_nil] at hi
 rcases (show i=0∨i=1∨i=2∨i=3 by omega) with rfl | rfl | rfl | rfl
 · simpa using h0
 · exact h1
 · exact h2
 · exact h3
theorem Keeps.write (s : MachineState) (a : BitVec 256) (j : Nat) (hj : j < 5)
  (dst : s.getReg .x12=dest j) : Keeps s (writeHash s a):=by
 intro x hx
 apply writeHash_getMem_ne
 all_goals rw [dst]; intro eq; subst x; apply absurd hx; unfold Protected
 all_goals interval_cases j <;> decide +kernel
theorem payload_safe (i : Nat) (hi : i < 8) (nz : i ≠ 0) :
  Protected (input + BitVec.ofNat 64 (8*i)):=by
 right
 rw [BitVec.toNat_add,BitVec.toNat_ofNat,show input.toNat=16776680 from rfl]
 omega
theorem high_bits (seed : BitVec 128) (x y : Word) (i : Nat) (nz : i ≠ 0) :
  ((seed ++ (0#64 ++ x)).setWidth 512).extractLsb' (64*i) 64 =
   ((seed ++ (0#64 ++ y)).setWidth 512).extractLsb' (64*i) 64 := by
 apply BitVec.eq_of_getLsbD_eq
 intro k hk
 simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_setWidth,BitVec.getLsbD_append,
  if_neg (show ¬ (64*i+k < 64) by omega)]
theorem key_tail (sk : SecretKey) (j i : Nat) (hi : i < 8) (nz : i ≠ 0) :
  keyWord sk 0 i=keyWord sk j i :=
 (key_extract sk 0 i hi).symm.trans ((high_bits (Flow.seedOf sk)
  (header 0) (header j) i nz).trans (key_extract sk j i hi))
theorem saved {v s : MachineState} (sk : SecretKey) (j : Nat)
    (before : ∀ i < 8,v.getMem (input + BitVec.ofNat 64 (8*i))=keyWord sk 0 i)
    (old : Keeps v s) (hd : s.getMem input=header j) :
    ∀ i < 8,s.getMem (input + BitVec.ofNat 64 (8*i))=keyWord sk j i:=by
  intro i hi
  by_cases h : i=0
  · subst i
    rw [show input + BitVec.ofNat 64 (8*0)=input by decide +kernel]
    exact hd
  · exact (old _ (payload_safe i hi h)).trans ((before i hi).trans (key_tail sk j i hi h))
end A156.KeyPrefix
end
section
namespace A156.KeyPrefix
open A156.Images ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
attribute [local irreducible] keygenImage
def request (sk : SecretKey) (j : Nat):=Flow.groupKey (Flow.seedOf sk) 3 0 0 j
theorem cont_eq (s : MachineState) (pc : Word) (hp : s.pc=pc)
  (sptr : s.getReg .x2=16775760) (g : s.getReg .x13=0) :
  cont.toState s pc=s:=by
 subst pc
 unfold cont prep
 rw [← SymState.toState_setReg,← SymState.toState_setReg,SymState.init_toState,
  set_same _ _ _ (by decide) (show s.getReg .x2=(E.c 16775760).eval s from sptr)]
 exact set_same _ _ _ (by decide) g
def st0 (sk : SecretKey):=fstState sk
def done0 (h : Hash) (sk : SecretKey):=writeHash (st0 sk) (h (request sk 0))
theorem keep0 (h : Hash) (sk : SecretKey) : Keeps (fstState sk) (done0 h sk) :=
 Keeps.write _ _ 0 (by decide) rfl
def st1 (h : Hash) (sk : SecretKey):=prf1.res.toState (done0 h sk)
def done1 (h : Hash) (sk : SecretKey):=writeHash (st1 h sk) (h (request sk 1))
theorem spill1 (s : MachineState) :
  (prf0.res.toState s).getMem 16775808=header 1:=by
 have w : (prf0.res.toState s).getMem 16775808=268447745:=by rfl
 exact w.trans (by decide +kernel)
theorem frame1 (s : MachineState) : Keeps s (prf1.res.toState s):=by
 intro x hx
 change (if x=input then (0#64 ||| s.getMem 16775808) else s.getMem x)=s.getMem x
 exact if_neg hx.notHeader
theorem head1 (s : MachineState) :
  (prf1.res.toState s).getMem input=s.getMem 16775808:=by
 change (0#64 ||| s.getMem 16775808)=_
 rw [BitVec.zero_or]
theorem keep1 (h : Hash) (sk : SecretKey) : Keeps (fstState sk) (done1 h sk) :=
 ((keep0 h sk).trans (frame1 _)).trans (Keeps.write _ _ 1 (by decide) rfl)
theorem ready1 (h : Hash) (sk : SecretKey) :
   Steps keygenImage (done0 h sk) 7 7 (st1 h sk)∧Ready sk 1 (st1 h sk):=by
 have b:=symRunAux_sound {} keygenImage (done0 h sk) _ _ _ _ _ prf1
   (at_cut _ _ (by decide) (by decide) (by decide))
   (by change ∀ o ∈ ([] : List Oblig),o.holds (done0 h sk); simp)
 rw [cont_eq (done0 h sk) 4564 rfl rfl rfl] at b
 have hold:=keep0 h sk
 have header_ok:=(head1 (done0 h sk)).trans
   ((hold _ (by unfold Protected; decide +kernel)).trans (spill1 (start sk)))
 exact ⟨b.1,b.2.2 rfl,rfl,allowed _ 1 (by decide) rfl rfl rfl,
   query _ sk 1 rfl rfl (saved sk 1 (first_words sk) (hold.trans (frame1 _)) header_ok)⟩
def st2 (h : Hash) (sk : SecretKey):=prf2.res.toState (done1 h sk)
def done2 (h : Hash) (sk : SecretKey):=writeHash (st2 h sk) (h (request sk 2))
theorem spill2 (s : MachineState) :
  (prf0.res.toState s).getMem 16775800=header 2:=by
 have w : (prf0.res.toState s).getMem 16775800=536883201:=by rfl
 exact w.trans (by decide +kernel)
theorem frame2 (s : MachineState) : Keeps s (prf2.res.toState s):=by
 intro x hx
 change (if x=input then (0#64 ||| s.getMem 16775800) else s.getMem x)=s.getMem x
 exact if_neg hx.notHeader
theorem head2 (s : MachineState) :
  (prf2.res.toState s).getMem input=s.getMem 16775800:=by
 change (0#64 ||| s.getMem 16775800)=_
 rw [BitVec.zero_or]
theorem keep2 (h : Hash) (sk : SecretKey) : Keeps (fstState sk) (done2 h sk) :=
 ((keep1 h sk).trans (frame2 _)).trans (Keeps.write _ _ 2 (by decide) rfl)
theorem ready2 (h : Hash) (sk : SecretKey) :
   Steps keygenImage (done1 h sk) 7 7 (st2 h sk)∧Ready sk 2 (st2 h sk):=by
 have b:=symRunAux_sound {} keygenImage (done1 h sk) _ _ _ _ _ prf2
   (at_cut _ _ (by decide) (by decide) (by decide))
   (by change ∀ o ∈ ([] : List Oblig),o.holds (done1 h sk); simp)
 rw [cont_eq (done1 h sk) 4596 rfl rfl rfl] at b
 have hold:=keep1 h sk
 have header_ok:=(head2 (done1 h sk)).trans
   ((hold _ (by unfold Protected; decide +kernel)).trans (spill2 (start sk)))
 exact ⟨b.1,b.2.2 rfl,rfl,allowed _ 2 (by decide) rfl rfl rfl,
   query _ sk 2 rfl rfl (saved sk 2 (first_words sk) (hold.trans (frame2 _)) header_ok)⟩
def st3 (h : Hash) (sk : SecretKey):=prf3.res.toState (done2 h sk)
def done3 (h : Hash) (sk : SecretKey):=writeHash (st3 h sk) (h (request sk 3))
theorem spill3 (s : MachineState) :
  (prf0.res.toState s).getMem 16775792=header 3:=by
 have w : (prf0.res.toState s).getMem 16775792=805318657:=by rfl
 exact w.trans (by decide +kernel)
theorem frame3 (s : MachineState) : Keeps s (prf3.res.toState s):=by
 intro x hx
 change (if x=input then (0#64 ||| s.getMem 16775792) else s.getMem x)=s.getMem x
 exact if_neg hx.notHeader
theorem head3 (s : MachineState) :
  (prf3.res.toState s).getMem input=s.getMem 16775792:=by
 change (0#64 ||| s.getMem 16775792)=_
 rw [BitVec.zero_or]
theorem keep3 (h : Hash) (sk : SecretKey) : Keeps (fstState sk) (done3 h sk) :=
 ((keep2 h sk).trans (frame3 _)).trans (Keeps.write _ _ 3 (by decide) rfl)
theorem ready3 (h : Hash) (sk : SecretKey) :
   Steps keygenImage (done2 h sk) 7 7 (st3 h sk)∧Ready sk 3 (st3 h sk):=by
 have b:=symRunAux_sound {} keygenImage (done2 h sk) _ _ _ _ _ prf3
   (at_cut _ _ (by decide) (by decide) (by decide))
   (by change ∀ o ∈ ([] : List Oblig),o.holds (done2 h sk); simp)
 rw [cont_eq (done2 h sk) 4628 rfl rfl rfl] at b
 have hold:=keep2 h sk
 have header_ok:=(head3 (done2 h sk)).trans
   ((hold _ (by unfold Protected; decide +kernel)).trans (spill3 (start sk)))
 exact ⟨b.1,b.2.2 rfl,rfl,allowed _ 3 (by decide) rfl rfl rfl,
   query _ sk 3 rfl rfl (saved sk 3 (first_words sk) (hold.trans (frame3 _)) header_ok)⟩
def st4 (h : Hash) (sk : SecretKey):=prf4.res.toState (done3 h sk)
def done4 (h : Hash) (sk : SecretKey):=writeHash (st4 h sk) (h (request sk 4))
theorem spill4 (s : MachineState) :
  (prf0.res.toState s).getMem 16775784=header 4:=by
 have w : (prf0.res.toState s).getMem 16775784=1073754113:=by rfl
 exact w.trans (by decide +kernel)
theorem frame4 (s : MachineState) : Keeps s (prf4.res.toState s):=by
 intro x hx
 change (if x=input then (0#64 ||| s.getMem 16775784) else s.getMem x)=s.getMem x
 exact if_neg hx.notHeader
theorem head4 (s : MachineState) :
  (prf4.res.toState s).getMem input=s.getMem 16775784:=by
 change (0#64 ||| s.getMem 16775784)=_
 rw [BitVec.zero_or]
theorem keep4 (h : Hash) (sk : SecretKey) : Keeps (fstState sk) (done4 h sk) :=
 ((keep3 h sk).trans (frame4 _)).trans (Keeps.write _ _ 4 (by decide) rfl)
theorem ready4 (h : Hash) (sk : SecretKey) :
   Steps keygenImage (done3 h sk) 7 7 (st4 h sk)∧Ready sk 4 (st4 h sk):=by
 have b:=symRunAux_sound {} keygenImage (done3 h sk) _ _ _ _ _ prf4
   (at_cut _ _ (by decide) (by decide) (by decide))
   (by change ∀ o ∈ ([] : List Oblig),o.holds (done3 h sk); simp)
 rw [cont_eq (done3 h sk) 4660 rfl rfl rfl] at b
 have hold:=keep3 h sk
 have header_ok:=(head4 (done3 h sk)).trans
   ((hold _ (by unfold Protected; decide +kernel)).trans (spill4 (start sk)))
 exact ⟨b.1,b.2.2 rfl,rfl,allowed _ 4 (by decide) rfl rfl rfl,
   query _ sk 4 rfl rfl (saved sk 4 (first_words sk) (hold.trans (frame4 _)) header_ok)⟩
end A156.KeyPrefix
end
section
namespace A156.KeyPrefix
open A156.Images A156.Yukon ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv A156.Paid A156.Cached OracleComp
attribute [local irreducible] keygenImage Riscv.execute
theorem tick {s t : MachineState} {sk : SecretKey} {j n : Nat}
    (h : Hash) (fuel : Nat) (l : Log) (c b : Nat)
    (steps : Steps keygenImage s n n t) (ready : Ready sk j t) :
    observe h (Riscv.execute keygenImage (fuel+1+n) s) l c b =
      observe h (Riscv.execute keygenImage fuel (writeHash t (h (request sk j))))
        ((request sk j,h (request sk j))::l) (c+n+130) (b+1):=by
  rw [steps.execute,map_eq_bind_pure_comp,Function.comp_def,observe_next,
    execute_hash _ ready.ec ready.req ready.valid,ready.input_eq]
  simp only [map_eq_bind_pure_comp,Function.comp_def]
  exact observe_hash h l (c+n) b (request sk j)
    (fun a=>Riscv.execute keygenImage fuel (writeHash t a))
def queries (h : Hash) (sk : SecretKey) : Log :=
 [(request sk 0,h (request sk 0)),(request sk 1,h (request sk 1)),
  (request sk 2,h (request sk 2)),(request sk 3,h (request sk 3)),
  (request sk 4,h (request sk 4))]
theorem prefix_run (h : Hash) (sk : SecretKey) (fuel : Nat) :
  observe h (Riscv.execute keygenImage (fuel+148) (start sk)) [] 0 0 =
  observe h (Riscv.execute keygenImage fuel (done4 h sk)) (queries h sk).reverse 793 5:=by
 have t0:=tick h (fuel+32) [] 0 0 (run _ (start_pc sk) (start_sp sk)).1 (first_ready sk)
 have t1:=tick h (fuel+24) [(request sk 0,h (request sk 0))] 245 1
  (ready1 h sk).1 (ready1 h sk).2
 have t2:=tick h (fuel+16) [(request sk 1,h (request sk 1)),(request sk 0,h (request sk 0))]
  382 2 (ready2 h sk).1 (ready2 h sk).2
 have t3:=tick h (fuel+8) [(request sk 2,h (request sk 2)),(request sk 1,h (request sk 1)),
  (request sk 0,h (request sk 0))] 519 3 (ready3 h sk).1 (ready3 h sk).2
 have t4:=tick h fuel [(request sk 3,h (request sk 3)),(request sk 2,h (request sk 2)),
  (request sk 1,h (request sk 1)),(request sk 0,h (request sk 0))] 656 4
  (ready4 h sk).1 (ready4 h sk).2
 exact (((t0.trans t1).trans t2).trans t3).trans t4
end A156.KeyPrefix
end

namespace A156.Assembly
open ShrincsGolf A156.Images A156.Yukon
def installed (s : Riscv.Image):=impl keygenImage s verifyImage
def candidate (s : Riscv.Image):=submitted (installed s)
end A156.Assembly
namespace A156.Assembly
open A156.Images A156.Yukon
def GenSimulation := ∀ sk,Agrees keygenImage (.keygen sk)
end A156.Assembly
