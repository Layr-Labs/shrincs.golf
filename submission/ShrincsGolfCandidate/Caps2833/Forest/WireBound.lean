import ShrincsGolfCandidate.Caps2833.Forest.WireParseSaved
import ShrincsGolfCandidate.Caps2833.Forest.DecodedState
import ShrincsGolfCandidate.Caps2833.WireDecodeComplete
import ShrincsGolfCandidate.Caps2833.Forest.DecodePointers
import ShrincsGolfCandidate.Caps2833.Forest.GateBound

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.WireCaller
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 F5Caps2833
open F5_2871.Machine.Rv F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 8192

theorem decoded_frame {s t:MachineState} {d:Decoded} (frame:MemEqOutside writes s t) (fs:DecodedState s d) : DecodedState t d :=by
  let safe:=fun (a:Word)=>∀r∈writes,a.toNat<r.1 ∨ r.2≤a.toNat
  have word (a:Word) (h:safe (alignToDword a)):t.getWord32 a=s.getWord32 a:=by
    unfold MachineState.getWord32;rw[frame _ h]
  have byte (a:Word) (h:safe (alignToDword a)):t.getByte a=s.getByte a:=by
    unfold MachineState.getByte;rw[frame _ h]
  have rows:∀j:Fin 12,safe (alignToDword (0x1b000c#64+.ofNat 64 (4*j.val))) ∧
    safe (alignToDword (0x1b003c#64+.ofNat 64 (4*j.val))) ∧ safe (alignToDword (0x1b006c#64+.ofNat 64 (4*j.val))) ∧
    ∀k:Fin 5,safe (alignToDword (0x1b009c#64+.ofNat 64 (5*j.val+k.val))) :=by dsimp only[safe];decide +kernel
  exact ⟨(word _ (by decide)).trans fs.height,(word _ (by decide)).trans fs.owner,(word _ (by decide)).trans fs.route,
    fun j=>(word _ (rows j).1).trans (fs.owners j),fun j=>(word _ (rows j).2.1).trans (fs.leaves j),
    fun j=>(word _ (rows j).2.2.1).trans (fs.offsets j),fun j k=>(byte _ ((rows j).2.2.2 k)).trans (fs.digits j k),
    (frame _ (by decide)).trans fs.position⟩

theorem decode_wire (s:MachineState) (raw:Wire.Raw) (d:Decoded) (pc:s.pc=0x2b04#64)
    (ptr:s.getReg .x9=0x1b00d8#64) (sp:s.getReg .x2=forestSp) (ra:s.getMem 0xdffff8#64=0x100c#64)
    (fs:DecodedState s d) (ro:Wire.RV.constantsAt verifyImage s) (wire:Wire.RV.wireAt s raw) :
    ∃ (t:MachineState) (k c:Nat),Steps verifyImage s k c t ∧ k≤c ∧ c≤38782 ∧ MemEqOutside writes s t ∧ DecodedState t d ∧
      (match Wire.decode d.route raw with
       | none=> t.pc=0x100c#64 ∧ t.getReg .x1=0x100c#64 ∧ t.getReg .x2=0xe00000#64 ∧ t.getReg .x10=1#64
       | some m=> t.pc=0x2b1c#64 ∧ t.getReg .x2=forestSp ∧ t.getMem 0xdffff8#64=0x100c#64 ∧ Wire.RV.outputAt t d.route m ∧
          ∀reg,reg∈[Reg.x8,.x9,.x18] → t.getReg reg=s.getReg reg) :=by
  have hr:(s.getWord32 0x1b0008#64).signExtend 64=.ofNat 64 (Wire.RV.routeN d.route):=by
    have word : s.getWord32 0x1b0008#64=.ofNat 32 d.route.toNat:=fs.route
    rw [word];cases d.route <;>rfl
  obtain ⟨t,n,c,path,bill,lim,fr,out⟩:=parse_saved WireCodec.decode_wire_spec s raw d.route pc ptr sp ra hr ro wire
  exact ⟨t,n,c,path,bill,lim,fr,decoded_frame fr fs,out⟩
#print axioms decode_wire
end ShrincsGolfCandidate.Caps2833.Forest.Physical.WireCaller
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.VerifiedPrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833 RowScalar CopyDecoded
set_option autoImplicit false
set_option maxHeartbeats 570000
set_option maxRecDepth 8192

structure Ready (d:Decoded) (m:Wire.Material) (s:MachineState) : Prop where
  pc:s.pc=0x2b1c#64
  stack:s.getReg .x2=forestSp
  ptr:s.getReg .x9=0x1b00d8#64
  claim:s.getReg .x8=0x1080#64
  obj:s.getReg .x18=0x1b0000#64
  fs:DecodedState s d
  material:Wire.RV.outputAt s d.route m
  ret:s.getMem 0xdffff8#64=0x100c#64
  pos:s.getMem 0x1100=.ofNat 64 (Address.flat d.position)

theorem wire_bytes {s t:MachineState} {raw:Wire.Raw} (eq:∀a,far a→t.getByte a=s.getByte a)
    (wire:Wire.RV.wireAt s raw) : Wire.RV.wireAt t raw:=by
  change readBuffer t 80 2833=raw
  rw [←wire];unfold readBuffer;apply congrArg (BitVec.ofNat _);apply Finset.sum_congr rfl
  intro i hi
  have b:=Finset.mem_range.mp hi
  rw [eq _ (Or.inl (by simp only[BitVec.toNat_ofNat];omega))]

theorem fixed_word {s t:MachineState} (eq:∀a,far a→t.getByte a=s.getByte a) (a:Word)
    (cert:a.toNat%8=0 ∧ a.toNat+8<2^64 ∧ ∀i:Fin 8,far (a+.ofNat 64 i.val)):
    t.getMem a=s.getMem a:=word_by_lanes _ cert.1 cert.2.1 (fun i=>eq _ (cert.2.2 i))

theorem parse (s:MachineState) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (raw:Wire.Raw) (msg:Message)
    (inputs:acceptEntry s x raw msg) (claim:s.getReg .x8=0x1080#64) :
    ∃ (t:MachineState) (k c:Nat),Steps verifyImage s k c t ∧ k≤c ∧ c≤45796 ∧
      t.getMem 0x20=s.getMem 0x20 ∧ t.getMem 0x28=s.getMem 0x28 ∧ Verify.Initial.ReadOnly t ∧
      (match Wire.decode d.route raw with
        | none=> t.pc=0x100c#64 ∧ t.getReg .x1=0x100c#64 ∧ t.getReg .x2=0xe00000#64 ∧ t.getReg .x10=1#64
        | some m=> Ready d m t) :=by
  obtain ⟨pc,sp,ra,di,_,wire,rom⟩:=inputs
  obtain ⟨u,n,b,first,cheap,bound,uc,_,us,regs,fs,pos,fr⟩:=digest_body false x d hit s pc sp (show Loaded false s from rom) di
  have uclaim:u.getReg .x8=0x1080#64:=(regs 1).trans claim
  have uptr:u.getReg .x9=0x1b00d8#64:=(regs 2).trans rfl
  have uobj:u.getReg .x18=0x1b0000#64:=(regs 3).trans rfl
  have uret:u.getMem 0xdffff8#64=0x100c#64:=(fixed_word fr _ (by unfold far;decide +kernel)).trans ra
  have uro:Verify.Initial.ReadOnly u:=by
    intro i hi
    have high:=rom_above false i hi
    change u.getByte (locationAt false i)=_
    rw [fr _ (Or.inr (Or.inr (Or.inr (by omega))))];exact rom i hi
  obtain ⟨t,n',b',next,lo,hi,rest,fs',done⟩:=WireCaller.decode_wire u raw d uc uptr us uret fs ((ro_iff u).2 uro) (wire_bytes fr wire)
  refine ⟨t,_,_,first.trans next,by omega,by omega,(rest _ (by decide)).trans (fixed_word fr _ (by unfold far;decide +kernel)),
    (rest _ (by decide)).trans (fixed_word fr _ (by unfold far;decide +kernel)),?_,?_⟩
  · exact uro.preserve (fun a h=>rest a (by simp [WireCaller.writes];omega))
  · cases h:Wire.decode d.route raw with
    | none => rw [h] at done;exact done
    | some m =>
      rw [h] at done
      obtain ⟨p,st,ret,material,kept⟩:=done
      exact ⟨p,st,(kept _ (by decide)).trans uptr,(kept _ (by decide)).trans uclaim,
        (kept _ (by decide)).trans uobj,fs',material,ret,(rest _ (by decide)).trans pos⟩
#print axioms parse
end ShrincsGolfCandidate.Caps2833.Forest.Physical.VerifiedPrefix
end
