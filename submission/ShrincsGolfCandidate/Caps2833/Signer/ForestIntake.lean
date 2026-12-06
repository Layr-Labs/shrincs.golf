import ShrincsGolfCandidate.Caps2833.Forest.SeedShift
import ShrincsGolfCandidate.Caps2833.Forest.Properties
import ShrincsGolfCandidate.Caps2833.Signer.SignReadOnly

set_option Elab.async false

noncomputable section
namespace ShrincsGolfCandidate.Caps2833.Signer.ForestRun
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Forest Forest.Physical Forest.Physical.SignerGate
open F5_2871.Machine.Rv F5_2871.Machine.Base F5_2871.Requests WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 650000

structure Hit (s:MachineState)(salt n:Nat)(d:Decoded):Prop where
 pc:s.pc=0x32d8#64
 stack:s.getReg .x2=0xdffea0#64
 saltPtr:s.getReg .x19=0x10a0#64
 saltWords:SaltAt s salt
 saltBound:salt<36079*2^113
 accepted:∃ x:BitVec 256,decode x=some d ∧ s.getReg .x10=x.extractLsb' 0 64 ∧
   s.getMem 0xdffee0=x.extractLsb' 64 64 ∧ s.getMem 0xdffee8=x.extractLsb' 128 64 ∧ s.getMem 0xdffef0=x.extractLsb' 192 64

def SearchResult (s t:MachineState)(o:Option (Nat×Nat×Decoded))(c:ExecCost):Prop:=
  Frame s t ∧ CallerSaved s t ∧ c.steps≤c.cycles ∧ c.cycles≤5740000000 ∧ c.calls=c.blocks ∧
  match o with
  | none=> t.pc=0x35f0#64 ∧ t.getReg .x2=0xdffea0#64 ∧ t.getReg .x10=1#64 ∧ c.blocks=1+saltTrials
  | some (salt,n,d)=>Hit t salt n d ∧ c.blocks=1+n

theorem buffer_cell (s:MachineState)(addr:Word)(al:addr.toNat%8=0)(bound:addr.toNat+32≤MEMORY_BYTES)
    (raw:BitVec 256)(read:readBuffer s addr.toNat 32=raw)(j:Fin 4):
  s.getMem (addr+BitVec.ofNat 64 (8*j.val))=raw.extractLsb' (64*j.val) 64:=by
  change readBuffer s addr.toNat (8*4)=_ at read
  rw [readBuffer_eq_packWords s addr 4 al (by change addr.toNat+32≤16777216 at bound;omega)] at read
  rw [←read]
  exact (unpackWord_packWords (fun j=>s.getMem (addr+BitVec.ofNat 64 (8*j.val))) j).symm

theorem start_search (s:MachineState)(sk:SecretKey)(msg:Message)(pc:s.pc=0x3004#64)(sp:s.getReg .x2=0xe00000#64)
    (key:readBuffer s 0 32=sk)(message:readBuffer s 48 32=msg)(rom:rodata s):
 SimRun signImage s (searchProgram sk msg) 1410000000 (SearchResult s):=by
  have ks:=buffer_cell s 0#64 (by decide) (by decide) sk key
  have ms:=buffer_cell s 48#64 (by decide) (by decide) msg message
  have k2:s.getMem 0x10#64=BitVec.ofNat 64 (word64 sk 2):=by
    simp only [word64,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact ks ⟨2,by decide⟩
  have k3:s.getMem 0x18#64=BitVec.ofNat 64 (word64 sk 3):=by
    simp only [word64,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    exact ks ⟨3,by decide⟩
  have hm:MsgAt s msg:=by
    intro j
    simp only [word64,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    simpa only [BitVec.ofNat_add] using ms j
  have scan:=search_from_entry s pc sp sk msg k2 k3 hm (Parameters.loaded rom)
  apply scan.conseq (by decide) 
  rintro t opt c ⟨fr,saved,seed,b,paid,cheap,cap,calls,out⟩ _
  subst c
  have ncap:b.cycles≤5739000000:=le_trans cap (by decide)
  have f:Frame s t:=by
    intro a where'
    apply fr
    rw [sign_dataBase] at where'
    intro z hz
    rcases List.mem_cons.mp hz with rfl|tail
    · change a.toNat<0xdffec0 ∨ 0xe00000≤a.toNat;omega
    · rcases List.mem_singleton.mp tail with rfl
      change a.toNat<0x10a0 ∨ 0x10b8≤a.toNat;omega
  refine ⟨f,saved,?_,?_,?_,?_⟩
  · change 14+(3708+b.steps)≤14+((3707+ORACLE_QUERY_RISCV_CYCLES)+b.cycles)
    change 14+(3708+b.steps)≤14+(3837+b.cycles);omega
  · change 14+((3707+ORACLE_QUERY_RISCV_CYCLES)+b.cycles)≤5740000000
    simp only [ORACLE_QUERY_RISCV_CYCLES];omega
  · change 0+(1+b.calls)=0+(1+b.blocks);rw [calls]
  · cases opt with
    | none=>
      obtain ⟨stop,flag,count,stack⟩:=out
      exact ⟨stop,stack,flag,by change 0+(1+b.blocks)=1+saltTrials;omega⟩
    | some v=>
      obtain ⟨salt,n,d⟩:=v
      obtain ⟨x,hit,sa,lo,hi,num,stop,env,rx,ram,ram',ram'',sa0⟩:=out
      have idx:n-1<2^25:=by change n≤0+33554432 at hi;omega
      have short:n-1<2^64:=by omega
      have high(q:Nat)(h:64≤q):salt/2^q=initialSalt seed/2^q:=by
        rw [sa,xor_high];exact Nat.lt_of_lt_of_le short (Nat.pow_le_pow_right (by decide) h)
      exact ⟨⟨stop,env.stack,env.salt,⟨sa0,by rw [high 64 le_rfl];exact env.middle,by rw [high 128 (by decide)];exact env.upper⟩,
         sa ▸ trial_salt_lt seed (n-1) idx, x,hit,rx,ram,ram',ram''⟩,by change 0+(1+b.blocks)=1+n;omega⟩
#print axioms start_search
end ShrincsGolfCandidate.Caps2833.Signer.ForestRun
