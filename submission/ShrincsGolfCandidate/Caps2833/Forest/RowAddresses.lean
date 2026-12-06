import ShrincsGolfCandidate.Caps2833.Forest.SuffixProbe
import ShrincsGolfCandidate.Caps2833.Forest.DecodedState
import ShrincsGolfCandidate.Caps2833.Forest.PairRequest

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def tmp (sg:Bool):Word:=if sg then 0xdffe38 else 0xdffe28
def stackAt (sg:Bool):Word:=if sg then 0xdffdc0 else 0xdffdb0
def rawAt (i:Nat):Word:=0xdfff58#64+.ofNat 64 (8*i)
def leafAt (sg:Bool) (j:Fin 12):Word:=tmp sg+10#64+.ofNat 64 j.val
def digitAt (sg:Bool) (j:Fin 12) (c:Fin 5):Word:=tmp sg+22#64+.ofNat 64 (5*j.val+c.val)
abbrev outsideRow (sg:Bool) (j:Fin 12) (a:Word) := a≠leafAt sg j ∧ ∀c:Fin 5,a≠digitAt sg j c

theorem rom_above (sg:Bool) (k:Nat) (hk:k<sizeFor sg) : 0xf00000≤(locationAt sg k).toNat :=by
  cases sg
  · change k<440000 at hk
    change 0xf00000≤(16337216#64+.ofNat 64 k).toNat
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  · change k<439936 at hk
    change 0xf00000≤(16337280#64+.ofNat 64 k).toNat
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega

theorem region (sg:Bool) (j:Fin 12) :
    accessValid (leafAt sg j) 1=true ∧ (leafAt sg j).toNat<0xf00000 ∧
    ∀c:Fin 5,accessValid (digitAt sg j c) 1=true ∧ (digitAt sg j c).toNat<0xf00000 ∧ leafAt sg j≠digitAt sg j c :=by
  have check:∀(b:Bool)(i:Fin 12), accessValid (leafAt b i) 1=true ∧ (leafAt b i).toNat<0xf00000 ∧
    ∀c:Fin 5,accessValid (digitAt b i c) 1=true ∧ (digitAt b i c).toNat<0xf00000 ∧ leafAt b i≠digitAt b i c :=by decide +kernel
  exact check sg j

theorem live_mem (sg:Bool) (j:Fin 12) :
    accessValid (stackAt sg) 8=true ∧ stackAt sg≠alignToDword (leafAt sg j) ∧
    (∀b:Fin 8,outsideRow sg j (stackAt sg+.ofNat 64 b.val)) ∧ ∀i:Fin 4,
      accessValid (rawAt i) 8=true ∧ rawAt i≠alignToDword (leafAt sg j) ∧ ∀b:Fin 8,outsideRow sg j (rawAt i+.ofNat 64 b.val) :=by
  have ck:∀(b:Bool)(k:Fin 12),
    accessValid (stackAt b) 8=true ∧ stackAt b≠alignToDword (leafAt b k) ∧
    (∀n:Fin 8,outsideRow b k (stackAt b+.ofNat 64 n.val)) ∧ ∀i:Fin 4,
      accessValid (rawAt i) 8=true ∧ rawAt i≠alignToDword (leafAt b k) ∧ ∀n:Fin 8,outsideRow b k (rawAt i+.ofNat 64 n.val) :=by
    decide +kernel
  exact ck sg j

theorem disjoint_row (sg:Bool) (j l:Fin 12) (ne:j≠l) :
    outsideRow sg j (leafAt sg l) ∧ ∀c:Fin 5,outsideRow sg j (digitAt sg l c) :=by
  have ck:∀(b:Bool)(i k:Fin 12), i≠k → outsideRow b i (leafAt b k) ∧ ∀c:Fin 5,outsideRow b i (digitAt b k c) :=by
    decide +kernel
  exact ck sg j l ne

theorem word_by_lanes {s t:MachineState} (a:Word) (al:a.toNat%8=0) (bound:a.toNat+8<2^64)
    (bytes:∀b:Fin 8,t.getByte (a+.ofNat 64 b.val)=s.getByte (a+.ofNat 64 b.val)) : t.getMem a=s.getMem a :=by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  let b:=k/8
  let r:=k%8
  have hb:b<8:=by dsimp[b];omega
  have hr:r<8:=by dsimp[r];omega
  have h:=congrArg (fun x:BitVec 8=>x.getLsbD r) (bytes ⟨b,hb⟩)
  have read (u:MachineState): u.getByte (a+.ofNat 64 b)=extractByte (u.getMem a) b:=by
    have e:=getByte_aligned_eq u a al 0 b hb (by omega)
    simp only [Nat.mul_zero,Nat.zero_add,BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.add_zero] at e
    exact e
  change (t.getByte (a+.ofNat 64 b)).getLsbD r=(s.getByte (a+.ofNat 64 b)).getLsbD r at h
  rw [read,read,extractByte_getLsbD,extractByte_getLsbD] at h
  have k':b*8+r=k:=by dsimp[b,r];omega
  simpa [hr,k'] using h

#print axioms word_by_lanes
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def pickVFWords : List (BitVec 32) := [0x00053603#32, 0x01b61693#32, 0x01b6d813#32, 0x01e85893#32, 0x01f8b693#32, 0x0016c493#32, 0x00149693#32, 0x00ffa717#32, 0x55670713#32, 0x00d706b3#32]
theorem pickVFCode : CodeAt verifyImage 0x31cc#64 pickVFWords :=
  Verify.Code.codeAt 2163 _ (by decide) (by decide +kernel)
shrincs_block pickVFSym := symRun {} pickVFWords 0x31cc#64 11
def pickSGWords : List (BitVec 32) := [0x00053603#32, 0x01b61693#32, 0x01b6d813#32, 0x01e85893#32, 0x01f8b693#32, 0x0016c493#32, 0x00149693#32, 0x00ff9717#32, 0x5d270713#32, 0x00d706b3#32]
theorem pickSGCode : CodeAt signImage 0x40b0#64 pickSGWords :=
  Signer.Code.codeAt 3116 _ (by decide) (by decide +kernel)
shrincs_block pickSGSym := symRun {} pickSGWords 0x40b0#64 11
abbrev pickResult (sg:Bool):=if sg then pickSGSym.res else pickVFSym.res
abbrev pickState (sg:Bool) (s:MachineState):=(pickResult sg).toState s
def gateReadVFWords : List (BitVec 32) := [0x0006d683#32]
theorem gateReadVFCode : CodeAt verifyImage 0x31f4#64 gateReadVFWords :=
  Verify.Code.codeAt 2173 _ (by decide) (by decide +kernel)
def gateReadSGWords : List (BitVec 32) := [0x0006d683#32]
theorem gateReadSGCode : CodeAt signImage 0x40d8#64 gateReadSGWords :=
  Signer.Code.codeAt 3126 _ (by decide) (by decide +kernel)
def admitVFWords : List (BitVec 32) := [0x02565713#32, 0x00100613#32, 0x2ed77063#32]
theorem admitVFCode : CodeAt verifyImage 0x31f8#64 admitVFWords :=
  Verify.Code.codeAt 2174 _ (by decide) (by decide +kernel)
shrincs_block admitVFSym := symRun {} admitVFWords 0x31f8#64 4
def admitSGWords : List (BitVec 32) := [0x02565713#32, 0x00100613#32, 0x2ed77063#32]
theorem admitSGCode : CodeAt signImage 0x40dc#64 admitSGWords :=
  Signer.Code.codeAt 3127 _ (by decide) (by decide +kernel)
shrincs_block admitSGSym := symRun {} admitSGWords 0x40dc#64 4
abbrev admitResult (sg:Bool):=if sg then admitSGSym.res else admitVFSym.res
abbrev admitState (sg:Bool) (s:MachineState):=(admitResult sg).toState s
def ownerHeadVFWords : List (BitVec 32) := [0x00348793#32, 0x00853683#32, 0x03248713#32, 0x01f00613#32]
theorem ownerHeadVFCode : CodeAt verifyImage 0x3204#64 ownerHeadVFWords :=
  Verify.Code.codeAt 2177 _ (by decide) (by decide +kernel)
shrincs_block ownerHeadVFSym := symRun {} ownerHeadVFWords 0x3204#64 5
def ownerHeadSGWords : List (BitVec 32) := [0x00348793#32, 0x00853683#32, 0x03248713#32, 0x01f00613#32]
theorem ownerHeadSGCode : CodeAt signImage 0x40e8#64 ownerHeadSGWords :=
  Signer.Code.codeAt 3130 _ (by decide) (by decide +kernel)
shrincs_block ownerHeadSGSym := symRun {} ownerHeadSGWords 0x40e8#64 5
abbrev ownerHeadResult (sg:Bool):=if sg then ownerHeadSGSym.res else ownerHeadVFSym.res
abbrev ownerHeadState (sg:Bool) (s:MachineState):=(ownerHeadResult sg).toState s
def routeStoreVFWords : List (BitVec 32) := [0x00958423#32]
theorem routeStoreVFCode : CodeAt verifyImage 0x3214#64 routeStoreVFWords :=
  Verify.Code.codeAt 2181 _ (by decide) (by decide +kernel)
def routeStoreSGWords : List (BitVec 32) := [0x00958423#32]
theorem routeStoreSGCode : CodeAt signImage 0x40f8#64 routeStoreSGWords :=
  Signer.Code.codeAt 3134 _ (by decide) (by decide +kernel)
def positionTestVFWords : List (BitVec 32) := [0x00c8e863#32]
theorem positionTestVFCode : CodeAt verifyImage 0x3218#64 positionTestVFWords :=
  Verify.Code.codeAt 2182 _ (by decide) (by decide +kernel)
shrincs_block positionTestVFSym := symRun {} positionTestVFWords 0x3218#64 2
def positionTestSGWords : List (BitVec 32) := [0x00c8e863#32]
theorem positionTestSGCode : CodeAt signImage 0x40fc#64 positionTestSGWords :=
  Signer.Code.codeAt 3135 _ (by decide) (by decide +kernel)
shrincs_block positionTestSGSym := symRun {} positionTestSGWords 0x40fc#64 2
abbrev positionTestResult (sg:Bool):=if sg then positionTestSGSym.res else positionTestVFSym.res
abbrev positionTestState (sg:Bool) (s:MachineState):=(positionTestResult sg).toState s
def positionHighVFWords : List (BitVec 32) := [0x01e61613#32, 0x00c80833#32, 0x0100006f#32]
theorem positionHighVFCode : CodeAt verifyImage 0x321c#64 positionHighVFWords :=
  Verify.Code.codeAt 2183 _ (by decide) (by decide +kernel)
shrincs_block positionHighVFSym := symRun {} positionHighVFWords 0x321c#64 4
def positionHighSGWords : List (BitVec 32) := [0x01e61613#32, 0x00c80833#32, 0x0100006f#32]
theorem positionHighSGCode : CodeAt signImage 0x4100#64 positionHighSGWords :=
  Signer.Code.codeAt 3136 _ (by decide) (by decide +kernel)
shrincs_block positionHighSGSym := symRun {} positionHighSGWords 0x4100#64 4
abbrev positionHighResult (sg:Bool):=if sg then positionHighSGSym.res else positionHighVFSym.res
abbrev positionHighState (sg:Bool) (s:MachineState):=(positionHighResult sg).toState s
def positionLowVFWords : List (BitVec 32) := [0x03f6d613#32, 0x00181813#32, 0x00c86833#32]
theorem positionLowVFCode : CodeAt verifyImage 0x3228#64 positionLowVFWords :=
  Verify.Code.codeAt 2186 _ (by decide) (by decide +kernel)
shrincs_block positionLowVFSym := symRun {} positionLowVFWords 0x3228#64 4
def positionLowSGWords : List (BitVec 32) := [0x03f6d613#32, 0x00181813#32, 0x00c86833#32]
theorem positionLowSGCode : CodeAt signImage 0x410c#64 positionLowSGWords :=
  Signer.Code.codeAt 3139 _ (by decide) (by decide +kernel)
shrincs_block positionLowSGSym := symRun {} positionLowSGWords 0x410c#64 4
abbrev positionLowResult (sg:Bool):=if sg then positionLowSGSym.res else positionLowVFSym.res
abbrev positionLowState (sg:Bool) (s:MachineState):=(positionLowResult sg).toState s
def positionStoreVFWords : List (BitVec 32) := [0x0105b023#32]
theorem positionStoreVFCode : CodeAt verifyImage 0x3234#64 positionStoreVFWords :=
  Verify.Code.codeAt 2189 _ (by decide) (by decide +kernel)
shrincs_block positionStoreVFSym := symRun {} positionStoreVFWords 0x3234#64 2
def positionStoreSGWords : List (BitVec 32) := [0x0105b023#32]
theorem positionStoreSGCode : CodeAt signImage 0x4118#64 positionStoreSGWords :=
  Signer.Code.codeAt 3142 _ (by decide) (by decide +kernel)
shrincs_block positionStoreSGSym := symRun {} positionStoreSGWords 0x4118#64 2
abbrev positionStoreResult (sg:Bool):=if sg then positionStoreSGSym.res else positionStoreVFSym.res
abbrev positionStoreState (sg:Bool) (s:MachineState):=(positionStoreResult sg).toState s
def ownerFinishVFWords : List (BitVec 32) := [0x00853803#32, 0x00000613#32, 0x00e6d6b3#32, 0x02f85813#32, 0xfff00713#32, 0x00f717bb#32, 0xfff7c793#32, 0x00f877b3#32]
theorem ownerFinishVFCode : CodeAt verifyImage 0x3238#64 ownerFinishVFWords :=
  Verify.Code.codeAt 2190 _ (by decide) (by decide +kernel)
shrincs_block ownerFinishVFSym := symRun {} ownerFinishVFWords 0x3238#64 9
def ownerFinishSGWords : List (BitVec 32) := [0x00853803#32, 0x00000613#32, 0x00e6d6b3#32, 0x02f85813#32, 0xfff00713#32, 0x00f717bb#32, 0xfff7c793#32, 0x00f877b3#32]
theorem ownerFinishSGCode : CodeAt signImage 0x411c#64 ownerFinishSGWords :=
  Signer.Code.codeAt 3143 _ (by decide) (by decide +kernel)
shrincs_block ownerFinishSGSym := symRun {} ownerFinishSGWords 0x411c#64 9
abbrev ownerFinishResult (sg:Bool):=if sg then ownerFinishSGSym.res else ownerFinishVFSym.res
abbrev ownerFinishState (sg:Bool) (s:MachineState):=(ownerFinishResult sg).toState s
def ownerStoreVFWords : List (BitVec 32) := [0x00f584a3#32]
theorem ownerStoreVFCode : CodeAt verifyImage 0x3258#64 ownerStoreVFWords :=
  Verify.Code.codeAt 2198 _ (by decide) (by decide +kernel)
def ownerStoreSGWords : List (BitVec 32) := [0x00f584a3#32]
theorem ownerStoreSGCode : CodeAt signImage 0x413c#64 ownerStoreSGWords :=
  Signer.Code.codeAt 3151 _ (by decide) (by decide +kernel)
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def fieldPC (owner:Bool):Nat:=if owner then 0x3258 else 0x3214
def fieldImm (owner:Bool):BitVec 12:=if owner then 9 else 8
def fieldAddress (sg owner:Bool):Word:=tmp sg+signExtend12 (fieldImm owner)
def fieldReg (owner:Bool):Reg:=if owner then .x15 else .x9
def fieldState (owner:Bool) (s:MachineState):=
  (s.setByte (s.getReg .x11+signExtend12 (fieldImm owner)) ((s.getReg (fieldReg owner)).truncate 8)).setPC (s.pc+4)

def fieldIns (owner:Bool):BitVec 32:=if owner then 0x00f584a3#32 else 0x00958423#32
theorem field_code (sg owner:Bool):CodeAt (image sg) (atPC sg (fieldPC owner)) [fieldIns owner] :=by
  cases sg <;>cases owner
  · exact routeStoreVFCode
  · exact ownerStoreVFCode
  · exact routeStoreSGCode
  · exact ownerStoreSGCode

theorem field_store (sg owner:Bool) (s:MachineState) (pc:s.pc=atPC sg (fieldPC owner)) (out:s.getReg .x11=tmp sg) :
    let t:=fieldState owner s
    Steps (image sg) s 1 1 t ∧ t.pc=atPC sg (fieldPC owner+4) ∧ (∀ r,t.getReg r=s.getReg r) ∧
    (∀a,t.getByte a=if a=fieldAddress sg owner then (s.getReg (fieldReg owner)).truncate 8 else s.getByte a) ∧
    ∀a,a≠alignToDword (fieldAddress sg owner) → t.getMem a=s.getMem a :=by
  have raw:fetch (image sg) s=some (.base (.SB .x11 (fieldReg owner) (fieldImm owner))) :=by
    have decoded:decodeInstruction (fieldIns owner)=some (.base (.SB .x11 (fieldReg owner) (fieldImm owner))):=by cases owner <;>rfl
    exact (CodeAt.fetch (field_code sg owner) s pc).trans decoded
  have ok:accessValid (s.getReg .x11+signExtend12 (fieldImm owner)) 1=true:=by rw[out];cases sg <;>cases owner <;>decide
  refine ⟨Steps.of_sb raw ok,?_,fun _=>rfl,?_,?_⟩
  · change s.pc+4#64=_;rw [pc];cases sg <;>cases owner <;>rfl
  · intro a
    change (s.setByte _ _).getByte a=_
    rw [out]
    by_cases eq:a=fieldAddress sg owner
    · rw [if_pos eq,eq];exact getByte_setByte_eq s _ _
    · rw [if_neg eq];exact getByte_setByte_ne s _ a _ eq
  · intro a ne
    change (s.setByte _ _).getMem a=_
    rw[out];exact getMem_setByte_ne _ _ _ a ne

theorem put_position (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x3234) (out:s.getReg .x11=tmp sg) :
    let t:=positionStoreState sg s
    Steps (image sg) s 1 1 t ∧ t.pc=atPC sg 0x3238 ∧ (∀r,t.getReg r=s.getReg r) ∧
    t.getMem (tmp sg)=s.getReg .x16 ∧ ∀a,a≠tmp sg→t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_,?_⟩
  · have ok:accessValid (s.getReg .x11) 8=true:=by rw[out];cases sg <;>decide
    cases sg
    · exact symRun_sound positionStoreVFSym positionStoreVFCode s pc (by simpa [Result.obligs,positionStoreVFSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] using ok)
    · exact symRun_sound positionStoreSGSym positionStoreSGCode s pc (by simpa [Result.obligs,positionStoreSGSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] using ok)
  · cases sg <;>rfl
  · cases sg
    · exact fun r=>SymState.regsPreserved (st:=positionStoreVFSym.res.st) (clob:=[]) (by decide) s _ r (by simp)
    · exact fun r=>SymState.regsPreserved (st:=positionStoreSGSym.res.st) (clob:=[]) (by decide) s _ r (by simp)
  · cases sg <;>simp [positionStoreState,positionStoreResult,Result.toState_getMem,positionStoreVFSym.res,positionStoreSGSym.res,memEval,Addr.eval,E.eval,out]
  · intro a ne
    cases sg <;>simp [positionStoreState,positionStoreResult,Result.toState_getMem,positionStoreVFSym.res,positionStoreSGSym.res,memEval,Addr.eval,E.eval,out,ne]
#print axioms field_store
#print axioms put_position
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem decoded_header (x:BitVec 256) (d:Decoded) (hit:decode x=some d) :
    let a:=word64 x 0
    let b:=word64 x 1
    let v:=a%137438953472
    d.route=decide (33285996544≤v) ∧ a/137438953472<gateSize d.route ∧
    flat d.position=(if d.route then v+33285996544 else 2*v+b/9223372036854775808%2) ∧
    d.owner=field b 47 (3+d.route.toNat) :=by
  unfold decode at hit
  dsimp only [Id.run] at hit
  split at hit
  · contradiction
  · rename_i h
    cases hit
    refine ⟨rfl,Nat.lt_of_not_ge h,?_,rfl⟩
    apply positionOfFlat_flat
    have low : word64 x 0 % 137438953472 < 137438953472 := Nat.mod_lt _ (by decide)
    split <;>simp_all only [decide_eq_true_eq,decide_eq_false_iff_not] <;>omega

theorem route_low (w:Word) : (((w <<< 27) >>> 27).toNat)=w.toNat%137438953472:=by
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
  omega

theorem route_test (w:Word) : ((((w <<< 27) >>> 27) >>> 30).ult 31#64)= !(routeOf w) :=by
  change decide (((((w <<< 27) >>> 27) >>> 30).toNat)<31) = !decide (33285996544≤w.toNat%137438953472)
  rw [BitVec.toNat_ushiftRight,route_low,Nat.shiftRight_eq_div_pow]
  by_cases h:33285996544≤w.toNat%137438953472 <;>simp[h] <;>omega

theorem owner_mask (r:Bool) : (BinOp.eval (.w .sll) 0xffffffffffffffff#64 (.ofNat 64 (3+r.toNat)) ^^^ 0xffffffffffffffff#64)=
    .ofNat 64 (2^(3+r.toNat)-1) :=by cases r <;>decide +kernel

theorem owner_bits (r:Bool) (w:Word) : ((w>>>47) &&& (.ofNat 64 (2^(3+r.toNat)-1))).toNat=field w.toNat 47 (3+r.toNat):=by
  have num:((BitVec.ofNat 64 (2^(3+r.toNat)-1)).toNat)=2^(3+r.toNat)-1:=by cases r <;>decide
  simp only [BitVec.toNat_and,BitVec.toNat_ushiftRight,num,Nat.and_two_pow_sub_one_eq_mod,field]

theorem low_position (v b:Word) (small:v.toNat<137438953472) :
    ((v<<<1)|||(b>>>63)).toNat=2*v.toNat+b.toNat/9223372036854775808%2:=by
  have top:(b>>>63).toNat<2:=by
    rw[BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow];have:=b.isLt;omega
  have eq:=bv_or_shift_eq_add (b:=v.toNat) (k:=1) top (by decide) (by omega)
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at eq
  rw[BitVec.or_comm,eq,BitVec.toNat_ofNat,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have:=b.isLt;omega
#print axioms low_position
#print axioms decoded_header
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

abbrev pickRegs:List Reg:=[.x9,.x12,.x13,.x14,.x16,.x17]
theorem pick_raw (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x31cc) (ptr:s.getReg .x10=0xdfff58#64) :
    let t:=pickState sg s
    let w:=s.getMem 0xdfff58#64
    let r:=routeOf w
    Steps (image sg) s 10 10 t ∧ t.pc=atPC sg 0x31f4 ∧ t.getReg .x12=w ∧ t.getReg .x16=(w<<<27)>>>27 ∧
    t.getReg .x17=(((w<<<27)>>>27)>>>30) ∧ t.getReg .x9=.ofNat 64 r.toNat ∧
    t.getReg .x13=locationAt sg (gateOff sg r) ∧ RegsPreserved pickRegs s t ∧ ∀a,t.getMem a=s.getMem a :=by
  dsimp only
  let w:=s.getMem 0xdfff58#64
  let f:=((w<<<27)>>>27)>>>30
  have cmp:f.ult 31#64= !(routeOf w):=route_test w
  have choose:((if f.ult 31#64 then 1#64 else 0#64) ^^^ 1#64)=.ofNat 64 (routeOf w).toNat:=by
    rw [cmp];cases routeOf w <;>rfl
  change (((if ((((w<<<27)>>>27)>>>30).ult 31#64) then 1#64 else 0#64) ^^^ 1#64))=_ at choose
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases sg
    · exact symRun_sound pickVFSym pickVFCode s pc (by simp [Result.obligs,pickVFSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr];decide)
    · exact symRun_sound pickSGSym pickSGCode s pc (by simp [Result.obligs,pickSGSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr];decide)
  · cases sg <;>rfl
  · cases sg <;>simpa [pickState,pickResult,Result.toState,SymState.toState_getReg,pickVFSym.res,pickSGSym.res,RegFile.get,E.eval,BinOp.eval,LoadKind.fromWord,Addr.eval,ptr]
  · cases sg <;>simp [pickState,pickResult,Result.toState,SymState.toState_getReg,pickVFSym.res,pickSGSym.res,RegFile.get,E.eval,BinOp.eval,LoadKind.fromWord,Addr.eval,ptr]
  · cases sg <;>simp [pickState,pickResult,Result.toState,SymState.toState_getReg,pickVFSym.res,pickSGSym.res,RegFile.get,E.eval,BinOp.eval,LoadKind.fromWord,Addr.eval,ptr]
  · cases sg <;>simpa [pickState,pickResult,Result.toState,SymState.toState_getReg,pickVFSym.res,pickSGSym.res,RegFile.get,E.eval,BinOp.eval,LoadKind.fromWord,Addr.eval,ptr,w,f] using choose
  · have c': ∀v:Word,((if ((v<<<27)>>>57).ult 31#64 then 1#64 else 0#64) ^^^ 1#64)=BitVec.ofNat 64 (routeOf v).toNat:=by
      intro v;rw[gate_bits];cases routeOf v <;>rfl
    have eq:∀(b r:Bool),(if b then 0xffd69e#64 else 0xffd73e#64)+(BitVec.ofNat 64 r.toNat <<< 1)=locationAt b (gateOff b r):=by decide +kernel
    cases sg
    · apply Eq.trans _ (eq false (routeOf w))
      simp [pickState,pickResult,Result.toState,SymState.toState_getReg,pickVFSym.res,RegFile.get,E.eval,BinOp.eval,LoadKind.fromWord,Addr.eval,ptr,c',w,f,BitVec.add_comm]
    · apply Eq.trans _ (eq true (routeOf w))
      simp [pickState,pickResult,Result.toState,SymState.toState_getReg,pickSGSym.res,RegFile.get,E.eval,BinOp.eval,LoadKind.fromWord,Addr.eval,ptr,c',w,f,BitVec.add_comm]
  · cases sg
    · exact SymState.regsPreserved (st:=pickVFSym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=pickSGSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl

abbrev readState (sg:Bool) (s:MachineState):=(s.setReg .x13 ((s.getHalfword (s.getReg .x13)).zeroExtend 64)).setPC (atPC sg 0x31f8)

theorem read_gate (sg r:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x31f4) (rom:Loaded sg s)
    (ptr:s.getReg .x13=locationAt sg (gateOff sg r)) :
    let t:=readState sg s
    Steps (image sg) s 1 1 t ∧ t.pc=atPC sg 0x31f8 ∧ t.getReg .x13=.ofNat 64 (gateSize r) ∧
    RegsPreserved [.x13] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  have ok:accessValid (s.getReg .x13) 2=true:=by rw[ptr];cases sg <;>cases r <;>decide
  have fetch':fetch (image sg) s=some (.base (.LHU .x13 .x13 0)):=by
    cases sg
    · exact CodeAt.fetch_at gateReadVFCode 0 0x0006d683#32 rfl s pc
    · exact CodeAt.fetch_at gateReadSGCode 0 0x0006d683#32 rfl s pc
  refine ⟨Steps.step fetch' ?_ (Steps.refl _),rfl,?_,?_,fun _=>rfl⟩
  · simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,signExtend12,ok,pc,readState]
    cases sg <;>rfl
  · change (s.getHalfword (s.getReg .x13)).zeroExtend 64=_
    rw[ptr];apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth,gate_loaded rom]
  · intro q hq
    have ne:q≠.x13:=by simpa using hq
    simp only [readState,MachineState.getReg_setPC];apply MachineState.getReg_setReg_ne <;>first | exact ne | exact Ne.symm ne
#print axioms pick_raw
#print axioms read_gate
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem admitted (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (s:MachineState)
    (pc:s.pc=atPC sg 0x31cc) (ptr:s.getReg .x10=0xdfff58#64) (rom:Loaded sg s) (digest:(s.getMem 0xdfff58#64).toNat=word64 x 0) :
    ∃ t,Steps (image sg) s 14 14 t ∧ t.pc=atPC sg 0x3204 ∧ t.getReg .x9=.ofNat 64 d.route.toNat ∧
      (t.getReg .x16).toNat=word64 x 0%137438953472 ∧ (t.getReg .x17).ult 31#64= !d.route ∧
      RegsPreserved pickRegs s t ∧ ∀a,t.getMem a=s.getMem a :=by
  let w:=s.getMem 0xdfff58#64
  obtain ⟨selected,cheap,_,_⟩:=decoded_header x d hit
  have r:routeOf w=d.route:=by unfold routeOf;rw[show w.toNat=word64 x 0 from digest];exact selected.symm
  obtain ⟨start,uc,ww,masked,flag,choice,addr,f1,m1⟩:=pick_raw sg s pc ptr
  let u:=pickState sg s
  obtain ⟨rd,vc,threshold,f2,m2⟩:=read_gate sg (routeOf w) u uc (loaded_mem rom m1) addr
  let v:=readState sg u
  let t:=admitState sg v
  have vv:v.getReg .x12=w:=(f2 _ (by decide)).trans ww
  have hm:(w>>>37).ult (v.getReg .x13)=true:=by
    change decide ((w>>>37).toNat<(v.getReg .x13).toNat)=true
    rw [threshold,r,BitVec.toNat_ofNat,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    have lim:gateSize d.route<2^64:=by cases d.route <;>decide
    rw[Nat.mod_eq_of_lt lim,digest];exact decide_eq_true cheap
  have seen:(v.getReg .x12>>>37).ult (v.getReg .x13)=true:=by rwa[vv]
  have pc':t.pc=atPC sg 0x3204:=by
    cases sg <;>simp [t,admitState,admitResult,Result.toState_pc,admitVFSym.res,admitSGSym.res,E.eval,BinOp.eval,CmpOp.eval,seen,atPC]
  have branch:Steps (image sg) v 3 3 t:=by
    cases sg
    · exact symRun_sound admitVFSym admitVFCode v vc (by trivial)
    · exact symRun_sound admitSGSym admitSGCode v vc (by trivial)
  have f3:RegsPreserved [.x12,.x14] v t:=by
    cases sg
    · exact SymState.regsPreserved (st:=admitVFSym.res.st) (by decide) v _
    · exact SymState.regsPreserved (st:=admitSGSym.res.st) (by decide) v _
  have both:RegsPreserved [.x12,.x13,.x14] u t:=f2.trans f3 (by decide) (by decide)
  refine ⟨t,start.trans (rd.trans branch),pc',(both _ (by decide)).trans (r ▸ choice),?_,?_,
    f1.trans both (by decide) (by decide),?_⟩
  · rw[both _ (by decide),masked,route_low,digest]
  · rw[both _ (by decide),flag,route_test,r]
  · have m3:∀a,t.getMem a=v.getMem a:=by cases sg <;>exact fun _=>rfl
    exact fun a=>(m3 a).trans ((m2 a).trans (m1 a))
#print axioms admitted
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem start_own (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x3204) (ptr:s.getReg .x10=0xdfff58#64)
    (r:Bool) (route:s.getReg .x9=.ofNat 64 r.toNat) :
    let t:=ownerHeadState sg s
    Steps (image sg) s 4 4 t ∧ t.pc=atPC sg 0x3214 ∧ t.getReg .x15=.ofNat 64 (3+r.toNat) ∧
    t.getReg .x14=.ofNat 64 (50+r.toNat) ∧ t.getReg .x13=s.getMem (rawAt 1) ∧ t.getReg .x12=31#64 ∧
    RegsPreserved [.x12,.x13,.x14,.x15] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have ok:accessValid (s.getReg .x10+8#64) 8=true:=by rw[ptr];decide
    cases sg
    · exact symRun_sound ownerHeadVFSym ownerHeadVFCode s pc (by simpa [Result.obligs,ownerHeadVFSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] using ok)
    · exact symRun_sound ownerHeadSGSym ownerHeadSGCode s pc (by simpa [Result.obligs,ownerHeadSGSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] using ok)
  · cases sg <;>rfl
  · cases sg <;>change s.getReg .x9+3#64=_ <;>rw [route] <;>cases r <;>rfl
  · cases sg <;>change s.getReg .x9+50#64=_ <;>rw [route] <;>cases r <;>rfl
  · cases sg <;>change s.getMem (s.getReg .x10+8#64)=_ <;>rw [ptr] <;>rfl
  · cases sg <;>rfl
  · cases sg
    · exact SymState.regsPreserved (st:=ownerHeadVFSym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=ownerHeadSGSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl

theorem position_regs (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (s:MachineState)
    (pc:s.pc=atPC sg 0x3218) (cond:(s.getReg .x17).ult 31#64= !d.route) (constant:s.getReg .x12=31#64)
    (low:(s.getReg .x16).toNat=word64 x 0%137438953472) (word:(s.getReg .x13).toNat=word64 x 1) :
    ∃ t,Steps (image sg) s 4 4 t ∧ t.pc=atPC sg 0x3234 ∧ t.getReg .x16=.ofNat 64 (flat d.position) ∧
      RegsPreserved [.x12,.x16] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  let u:=positionTestState sg s
  have branch:Steps (image sg) s 1 1 u:=by
    cases sg
    · exact symRun_sound positionTestVFSym positionTestVFCode s pc (by trivial)
    · exact symRun_sound positionTestSGSym positionTestSGCode s pc (by trivial)
  have where':u.pc=(if (s.getReg .x17).ult (s.getReg .x12) then atPC sg 0x3228 else atPC sg 0x321c):=by cases sg <;>rfl
  have hold:∀q,u.getReg q=s.getReg q:=by
    cases sg
    · exact fun q=>SymState.regsPreserved (st:=positionTestVFSym.res.st) (clob:=[]) (by decide) s _ q (by simp)
    · exact fun q=>SymState.regsPreserved (st:=positionTestSGSym.res.st) (clob:=[]) (by decide) s _ q (by simp)
  have unchanged:∀a,u.getMem a=s.getMem a:=by cases sg <;>exact fun _=>rfl
  have p:flat d.position=(if d.route then word64 x 0%137438953472+33285996544 else 2*(word64 x 0%137438953472)+word64 x 1/9223372036854775808%2):=(decoded_header x d hit).2.2.1
  have small:(s.getReg .x16).toNat<137438953472:=low ▸ Nat.mod_lt _ (by decide)
  rw[constant,cond] at where'
  cases route:d.route with
  | false=>
    rw[route] at where' p
    have step:Steps (image sg) u 3 3 (positionLowState sg u):=by
      cases sg
      · exact symRun_sound positionLowVFSym positionLowVFCode u where' (by trivial)
      · exact symRun_sound positionLowSGSym positionLowSGCode u where' (by trivial)
    have rr:RegsPreserved [.x12,.x16] u (positionLowState sg u):=by
      cases sg
      · exact SymState.regsPreserved (st:=positionLowVFSym.res.st) (by decide) u _
      · exact SymState.regsPreserved (st:=positionLowSGSym.res.st) (by decide) u _
    have value:(positionLowState sg u).getReg .x16=(u.getReg .x16<<<1)|||(u.getReg .x13>>>63):=by cases sg <;>rfl
    refine ⟨_,branch.trans step,by cases sg <;>rfl,?_,fun q h=>(rr q h).trans (hold q),by cases sg <;>exact unchanged⟩
    rw[value,hold,hold];apply SuffixSteps.natword;rw[low_position _ _ small,low,word];exact p.symm
  | true=>
    rw[route] at where' p
    have step:Steps (image sg) u 3 3 (positionHighState sg u):=by
      cases sg
      · exact symRun_sound positionHighVFSym positionHighVFCode u where' (by trivial)
      · exact symRun_sound positionHighSGSym positionHighSGCode u where' (by trivial)
    have rr:RegsPreserved [.x12,.x16] u (positionHighState sg u):=by
      cases sg
      · exact SymState.regsPreserved (st:=positionHighVFSym.res.st) (by decide) u _
      · exact SymState.regsPreserved (st:=positionHighSGSym.res.st) (by decide) u _
    have value:(positionHighState sg u).getReg .x16=u.getReg .x16+(u.getReg .x12<<<30):=by cases sg <;>rfl
    refine ⟨_,branch.trans step,by cases sg <;>rfl,?_,fun q h=>(rr q h).trans (hold q),by cases sg <;>exact unchanged⟩
    rw[value,hold,hold,constant];apply SuffixSteps.natword
    rw[BitVec.toNat_add,show (31#64<<<30).toNat=33285996544 by decide,Nat.mod_eq_of_lt (by omega),low];exact p.symm
#print axioms start_own
#print axioms position_regs
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

theorem finish_own (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (s:MachineState)
    (pc:s.pc=atPC sg 0x3238) (ptr:s.getReg .x10=0xdfff58#64)
    (lo:(s.getMem (rawAt 1)).toNat=word64 x 1) (word:(s.getReg .x13).toNat=word64 x 1)
    (h:s.getReg .x15=.ofNat 64 (3+d.route.toNat)) (shift:s.getReg .x14=.ofNat 64 (50+d.route.toNat)) :
    let t:=ownerFinishState sg s
    Steps (image sg) s 8 8 t ∧ t.pc=atPC sg 0x3258 ∧ t.getReg .x12=0#64 ∧ t.getReg .x14=0xffffffffffffffff#64 ∧
    (t.getReg .x13).toNat=word64 x 1 >>> (47+(3+d.route.toNat)) ∧ t.getReg .x15=.ofNat 64 d.owner ∧
    RegsPreserved [.x12,.x13,.x14,.x15,.x16] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have ok:accessValid (s.getReg .x10+8#64) 8=true:=by rw[ptr];decide
    cases sg
    · exact symRun_sound ownerFinishVFSym ownerFinishVFCode s pc (by simpa [Result.obligs,ownerFinishVFSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] using ok)
    · exact symRun_sound ownerFinishSGSym ownerFinishSGCode s pc (by simpa [Result.obligs,ownerFinishSGSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval] using ok)
  · cases sg <;>rfl
  · cases sg <;>rfl
  · cases sg <;>rfl
  · have a:(ownerFinishState sg s).getReg .x13=s.getReg .x13 >>> ((s.getReg .x14).toNat%64):=by cases sg <;>rfl
    have dk:∀r:Bool,(BitVec.ofNat 64 (50+r.toNat)).toNat%64=47+(3+r.toNat):=by decide
    rw[a,shift,dk,BitVec.toNat_ushiftRight,word]
  · have a:(ownerFinishState sg s).getReg .x15=(s.getMem (s.getReg .x10+8#64)>>>47) &&&
       ((BinOp.eval (.w .sll) 0xffffffffffffffff#64 (s.getReg .x15)) ^^^ 0xffffffffffffffff#64):=by
      cases sg <;>rfl
    apply SuffixSteps.natword
    rw[a,h,owner_mask,ptr]
    change (((s.getMem (rawAt 1)>>>47) &&& .ofNat 64 (2^(3+d.route.toNat)-1))).toNat=_
    rw[owner_bits,lo];exact (decoded_header x d hit).2.2.2.symm
  · cases sg
    · exact SymState.regsPreserved (st:=ownerFinishVFSym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=ownerFinishSGSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl
#print axioms finish_own
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 8192

abbrev headerChanges:List Reg:=[.x9,.x12,.x13,.x14,.x15,.x16,.x17]
structure PositionData (sg:Bool) (x:BitVec 256) (d:Decoded) (s:MachineState) : Prop where
  route:s.getReg .x9=.ofNat 64 d.route.toNat
  h:s.getReg .x15=.ofNat 64 (3+d.route.toNat)
  shift:s.getReg .x14=.ofNat 64 (50+d.route.toNat)
  word:(s.getReg .x13).toNat=word64 x 1
  position:s.getMem (tmp sg)=.ofNat 64 (flat d.position)
  routeByte:s.getByte (fieldAddress sg false)=.ofNat 8 d.route.toNat

theorem position (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (s:MachineState)
    (pc:s.pc=atPC sg 0x31cc) (ptr:s.getReg .x10=0xdfff58#64) (dest:s.getReg .x11=tmp sg)
    (rom:Loaded sg s) (raw:∀i:Fin 4,(s.getMem (rawAt i.val)).toNat=word64 x i.val) :
    ∃ t,Steps (image sg) s 24 24 t ∧ t.pc=atPC sg 0x3238 ∧ RegsPreserved headerChanges s t ∧
      PositionData sg x d t ∧ ∀a,a≠tmp sg→a≠alignToDword (fieldAddress sg false)→t.getMem a=s.getMem a :=by
  obtain ⟨a,pick,ac,rt,lo,flag,r1,m1⟩:=admitted sg x d hit s pc ptr rom (raw 0)
  obtain ⟨head,bc,hh,shift,word,limit,r2,m2⟩:=start_own sg a ac ((r1 _ (by decide)).trans ptr) d.route rt
  let b:=ownerHeadState sg a
  have rab:RegsPreserved headerChanges s b:=r1.trans r2 (by decide) (by decide)
  have br:b.getReg .x9=.ofNat 64 d.route.toNat:=(r2 _ (by decide)).trans rt
  obtain ⟨store,cc,r3,bytes,m3⟩:=field_store sg false b bc ((rab _ (by decide)).trans dest)
  let c:=fieldState false b
  have bw:(c.getReg .x13).toNat=word64 x 1:=by rw[r3,word,m1];exact raw 1
  obtain ⟨u,walk,uc,atPos,r4,m4⟩:=position_regs sg x d hit c cc (by rw[r3,r2 _ (by decide)];exact flag)
    ((r3 _).trans limit) (by rw[r3,r2 _ (by decide)];exact lo) bw
  have rc:RegsPreserved headerChanges s c:=fun q h=>(r3 q).trans (rab q h)
  have ru:RegsPreserved headerChanges s u:=rc.trans r4 (by decide) (by decide)
  obtain ⟨save,tc,r5,val,m5⟩:=put_position sg u uc ((ru _ (by decide)).trans dest)
  let t:=positionStoreState sg u
  have reg (q:Reg) (n:q∉[Reg.x12,.x16]):t.getReg q=b.getReg q:=(r5 q).trans ((r4 q n).trans (r3 q))
  refine ⟨t,(((pick.trans head).trans store).trans walk).trans save,tc,fun q h=>(r5 q).trans (ru q h),
    ⟨(reg _ (by decide)).trans br,(reg _ (by decide)).trans hh,(reg _ (by decide)).trans shift,?_,val.trans atPos,?_⟩,?_⟩
  · rw[reg _ (by decide),word,m1];exact raw 1
  · have ne:alignToDword (fieldAddress sg false)≠tmp sg:=by cases sg <;>decide
    have byte:t.getByte (fieldAddress sg false)=c.getByte (fieldAddress sg false):=by
      unfold MachineState.getByte;rw[m5 _ ne,m4]
    rw[byte,bytes,if_pos rfl]
    change (b.getReg .x9).truncate 8=_
    rw[br];cases d.route <;>rfl
  · intro j a1 a2;exact (m5 j a1).trans ((m4 j).trans ((m3 j a2).trans ((m2 j).trans (m1 j))))
#print axioms position
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

structure FirstFields (sg:Bool) (d:Decoded) (s:MachineState) : Prop where
  position:s.getMem (tmp sg)=.ofNat 64 (flat d.position)
  route:s.getByte (fieldAddress sg false)=.ofNat 8 d.route.toNat
  owner:s.getByte (fieldAddress sg true)=.ofNat 8 d.owner

theorem scalar_fields (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (s:MachineState)
    (pc:s.pc=atPC sg 0x31cc) (ptr:s.getReg .x10=0xdfff58#64) (dest:s.getReg .x11=tmp sg)
    (rom:Loaded sg s) (raw:∀i:Fin 4,(s.getMem (rawAt i.val)).toNat=word64 x i.val) :
    ∃t,Steps (image sg) s 33 33 t ∧ t.pc=atPC sg 0x325c ∧ RegsPreserved headerChanges s t ∧
      t.getReg .x9=.ofNat 64 d.route.toNat ∧ t.getReg .x12=0#64 ∧ t.getReg .x14=0xffffffffffffffff#64 ∧
      (t.getReg .x13).toNat=word64 x 1 >>> (47+(3+d.route.toNat)) ∧ FirstFields sg d t ∧
      ∀a,a≠tmp sg→a≠tmp sg+8#64→t.getMem a=s.getMem a :=by
  obtain ⟨u,first,uc,r1,fields,m1⟩:=position sg x d hit s pc ptr dest rom raw
  have al (own:Bool):alignToDword (fieldAddress sg own)=tmp sg+8#64:=by cases sg <;>cases own <;>decide
  have ne:∀(b:Bool),rawAt 1≠tmp b ∧ rawAt 1≠tmp b+8#64:=by decide +kernel
  have live:(u.getMem (rawAt 1)).toNat=word64 x 1:=by rw[m1 _ (ne sg).1 (al false ▸ (ne sg).2)];exact raw 1
  obtain ⟨next,vc,sz,ones,high,own,r2,m2⟩:=finish_own sg x d hit u uc ((r1 _ (by decide)).trans ptr) live fields.word fields.h fields.shift
  let v:=ownerFinishState sg u
  have both:RegsPreserved headerChanges s v:=r1.trans r2 (by decide) (by decide)
  obtain ⟨store,done,hold,bytes,endMem⟩:=field_store sg true v vc ((both _ (by decide)).trans dest)
  let t:=fieldState true v
  refine ⟨t,(first.trans next).trans store,done,fun q h=>(hold _).trans (both q h),
    (hold _).trans ((r2 _ (by decide)).trans fields.route),(hold _).trans sz,(hold _).trans ones,
    by rw[hold];exact high,⟨?_,?_,?_⟩,?_⟩
  · rw[endMem _ (by cases sg <;>decide),m2];exact fields.position
  · have ne:fieldAddress sg false≠fieldAddress sg true:=by cases sg <;>decide
    rw[bytes,if_neg ne,bytes_same m2];exact fields.routeByte
  · rw[bytes,if_pos rfl]
    change (v.getReg .x15).truncate 8=_
    rw[own];apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
  · intro a atmp af;exact (endMem a (al true ▸ af)).trans ((m2 a).trans (m1 a atmp (al false ▸ af)))
#print axioms scalar_fields
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

abbrev rowClobbers:List Reg:=.x12::allChanges

structure Invariant (sg:Bool) (x:BitVec 256) (d:Decoded) (s:MachineState) : Prop where
  rom : Loaded sg s
  stack : s.getReg .x2=stackAt sg
  input : s.getReg .x10=0xdfff58#64
  leaves : s.getReg .x15=tmp sg+10#64
  digits : s.getReg .x11=tmp sg+22#64
  words : ∀i:Fin 4,(s.getMem (rawAt i.val)).toNat=word64 x i.val
  table : s.getMem (stackAt sg)=locationAt sg (offsetOf sg 0xffdf0c 0xffdf12)
  rankLanePtr : s.getReg .x5=locationAt sg (laneOff sg 0)
  low : s.getReg .x17=locationAt sg (RomParams.lowOff sg 0)
  shift : s.getReg .x6=locationAt sg (shiftOff sg 0)
  ones : s.getReg .x14=0xffffffffffffffff#64
  high : (s.getReg .x13).toNat=word64 x 1 >>> (47+(3+d.route.toNat))
  rows : s.getReg .x28=locationAt sg (CdfRom.rowOff sg d.route 0)
  groups : s.getReg .x30=locationAt sg (offsetOf sg 0xffd82c 0xffd832)
  base : s.getReg .x9=locationAt sg (shapeOff sg d.route 0)
  weights : s.getReg .x18=locationAt sg (wtOff sg 0)
  stride : s.getReg .x20=38#64
  size : s.getReg .x21=190#64

theorem Invariant.inputs {sg:Bool} {x:BitVec 256} {d:Decoded} {s:MachineState} (env:Invariant sg x d s)
    (j:Fin 12) (row:s.getReg .x12=.ofNat 64 j.val) : Inputs sg x d j s :=by
  obtain ⟨write,below,all⟩:=region sg j
  obtain ⟨stack,split,_,data⟩:=live_mem sg j
  let k:Fin 4:=⟨rankLane j,(scalar_shape j).2.2⟩
  have lf:leafAddr s j=leafAt sg j:=by unfold leafAddr leafAt;rw [env.leaves]
  have dg (k:Fin 5):destination s j k=digitAt sg j k:=by unfold destination digitAt;rw [env.digits]
  have rk:rankAddress s j=rawAt k:=by unfold rankAddress rawAt;rw [env.input]
  have second:s.getReg .x10+8#64=rawAt 1:=by rw[env.input];rfl
  have outside {a:Word} (small:a.toNat<0xf00000) (k:Nat) (hk:k<sizeFor sg) : locationAt sg k≠a:=by
    intro eq;have big:=rom_above sg k hk;rw[eq] at big;omega
  exact ⟨row,env.rom,second ▸ (data 1).1,second ▸ env.words 1,env.rankLanePtr,lf ▸ write,
    fun k hk=>lf ▸ outside below k hk,rk ▸ (data k).1,rk ▸ env.words k,by rw [rk,lf];exact (data k).2.1,
    env.low,env.shift,env.ones,env.high,env.rows,env.groups,env.stack ▸ stack,env.stack ▸ env.table,
    by rwa [env.stack,lf],⟨fun c=>dg c ▸ (all c).1,fun c k hk=>dg c ▸ outside (all c).2.1 k hk⟩,
    env.base,env.weights,env.stride,env.size,fun c=>by rw[lf,dg];exact (all c).2.2⟩

theorem Invariant.transfer {sg:Bool} {x:BitVec 256} {d:Decoded} {s t:MachineState} (env:Invariant sg x d s)
    (j:Fin 12) (frame:RegsPreserved rowClobbers s t) (rom:Loaded sg t)
    (unchanged:∀a,outsideRow sg j a → t.getByte a=s.getByte a) : Invariant sg x d t :=by
  obtain ⟨_,_,stack,data⟩:=live_mem sg j
  have st:t.getMem (stackAt sg)=s.getMem (stackAt sg):=word_by_lanes _
    (by cases sg <;>decide) (by cases sg <;>decide) (fun b=>unchanged _ (stack b))
  have raw (i:Fin 4):t.getMem (rawAt i)=s.getMem (rawAt i):=by
    have chk:∀i:Fin 4,(rawAt i).toNat%8=0 ∧ (rawAt i).toNat+8<2^64:=by decide +kernel
    exact word_by_lanes _ (chk i).1 (chk i).2 (fun b=>unchanged _ ((data i).2.2 b))
  exact ⟨rom,(frame _ (by decide)).trans env.stack,(frame _ (by decide)).trans env.input,
    (frame _ (by decide)).trans env.leaves,(frame _ (by decide)).trans env.digits,
    fun i=>by rw[raw];exact env.words i,st.trans env.table,(frame _ (by decide)).trans env.rankLanePtr,
    (frame _ (by decide)).trans env.low,(frame _ (by decide)).trans env.shift,(frame _ (by decide)).trans env.ones,
    by rw[frame _ (by decide)];exact env.high,(frame _ (by decide)).trans env.rows,(frame _ (by decide)).trans env.groups,
    (frame _ (by decide)).trans env.base,(frame _ (by decide)).trans env.weights,
    (frame _ (by decide)).trans env.stride,(frame _ (by decide)).trans env.size⟩
#print axioms Invariant.inputs
#print axioms Invariant.transfer
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

theorem increment (sg:Bool) (j:Fin 12) (s:MachineState) (pc:s.pc=atPC sg 0x32cc) (row:s.getReg .x12=.ofNat 64 j.val) :
    let t:=nextRowState sg s
    Steps (image sg) s 3 3 t ∧ t.pc=(if j.val+1=12 then atPC sg 0x34dc else atPC sg 0x32d8) ∧
    t.getReg .x12=.ofNat 64 (j.val+1) ∧ RegsPreserved [.x12,.x16] s t ∧ ∀a,t.getMem a=s.getMem a :=by
  dsimp only
  have cmp:∀i:Fin 12,(BitVec.ofNat 64 i.val+1#64=12#64)↔i.val+1=12:=by decide +kernel
  refine ⟨nextRow_run sg s pc,?_,?_,?_,?_⟩
  · cases sg <;>simp [nextRowState,nextRowResult,Result.toState_pc,nextRowVerifySym.res,nextRowSignSym.res,E.eval,BinOp.eval,CmpOp.eval,row,atPC,cmp]
  · have step:(nextRowState sg s).getReg .x12=s.getReg .x12+1#64:=by cases sg <;>rfl
    rw [step,row,BitVec.ofNat_add]
  · cases sg
    · exact SymState.regsPreserved (st:=nextRowVerifySym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=nextRowSignSym.res.st) (by decide) s _
  · cases sg <;>exact fun _=>rfl

theorem advance (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (j:Fin 12) (s:MachineState)
    (pc:s.pc=atPC sg 0x32d8) (env:Invariant sg x d s) (reg:s.getReg .x12=.ofNat 64 j.val) :
    ∃ (t:MachineState) (st cyc:Nat),Steps (image sg) s st cyc t ∧ st≤cyc ∧ cyc≤167+cost d j ∧
      t.pc=(if j.val+1=12 then atPC sg 0x34dc else atPC sg 0x32d8) ∧ t.getReg .x12=.ofNat 64 (j.val+1) ∧
      RegsPreserved rowClobbers s t ∧ Invariant sg x d t ∧ t.getByte (leafAt sg j)=.ofNat 8 (d.leaves j) ∧
      (∀k:Fin 5,t.getByte (digitAt sg j k)=.ofNat 8 (d.digits j k)) ∧ ∀a,outsideRow sg j a → t.getByte a=s.getByte a :=by
  obtain ⟨u,n,c,start,cheap,bill,uc,r1,ro,leaf,digits,far⟩:=row sg x d hit j s pc (env.inputs j reg)
  obtain ⟨finish,tc,next,r2,m2⟩:=increment sg j u uc ((r1 _ (by decide)).trans reg)
  let t:=nextRowState sg u
  have regs:RegsPreserved rowClobbers s t:=r1.trans r2 (by decide) (by decide)
  have lf:leafAddr s j=leafAt sg j:=by unfold leafAddr leafAt;rw [env.leaves]
  have dg (k:Fin 5):destination s j k=digitAt sg j k:=by unfold destination digitAt;rw [env.digits]
  have outside:∀a,outsideRow sg j a → t.getByte a=s.getByte a:=by
    intro a h;rw [bytes_same m2,far _ (lf ▸ h.1) (fun k=>dg k ▸ h.2 k)]
  exact ⟨t,_,_,start.trans finish,by omega,by omega,tc,next,regs,env.transfer j regs (loaded_mem ro m2) outside,
    by rw [bytes_same m2,←lf];exact leaf,fun k=>by rw[bytes_same m2,←dg];exact digits k,outside⟩

#print axioms advance
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns Suffix
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def rowFee (j:Nat):Nat:=185+27*(4+(if j=5 then 1 else 0))+16*(rowWeight j+(4+(if j=5 then 1 else 0)))
def rowFees : Nat→Nat
  | 0=>0
  | n+1=>rowFee (12-(n+1))+rowFees n

theorem fee_bound (d:Decoded) (j:Fin 12) : 167+cost d j≤rowFee j.val :=by
  obtain ⟨len,_,_,_⟩:=lexical_size d.route j
  have b:=row_reads_le (suffix (RomParams.shape d.route j)) (rowCaps d.route j) 0 (rowWeight j) (chosen d j)
  rw [len] at b
  unfold cost rowFee
  change _≤185+27*columnCount j+16*(rowWeight j+columnCount j)
  omega

def Written (sg:Bool) (d:Decoded) (s:MachineState) (j:Fin 12) : Prop :=
  s.getByte (leafAt sg j)=.ofNat 8 (d.leaves j) ∧ ∀c:Fin 5,s.getByte (digitAt sg j c)=.ofNat 8 (d.digits j c)

theorem run_tail (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (n i:Nat) (total:i+n=12)
    (s:MachineState) (pc:s.pc=(if n=0 then atPC sg 0x34dc else atPC sg 0x32d8))
    (env:Invariant sg x d s) (reg:s.getReg .x12=.ofNat 64 i) :
    ∃ (t:MachineState) (st cyc:Nat),Steps (image sg) s st cyc t ∧ st≤cyc ∧ cyc≤rowFees n ∧
      t.pc=atPC sg 0x34dc ∧ t.getReg .x12=12#64 ∧ RegsPreserved rowClobbers s t ∧ Invariant sg x d t ∧
      (∀j:Fin 12,i≤j.val → Written sg d t j) ∧
      ∀a,(∀j:Fin 12,i≤j.val → outsideRow sg j a) → t.getByte a=s.getByte a :=by
  induction n generalizing i s with
  | zero=>
    have idx:i=12:=by omega
    exact ⟨s,0,0,.refl _,by decide,by decide,by simpa using pc,by simpa [idx] using reg,fun _ _=>rfl,env,
      fun j _=>by have:=j.isLt;omega,fun _ _=>rfl⟩
  | succ k ih=>
    let j:Fin 12:=⟨i,by omega⟩
    obtain ⟨u,n,c,first,cheap,bill,uc,num,r1,ur,lf,dg,far⟩:=advance sg x d hit j s (by simpa using pc) env reg
    have jump:u.pc=(if k=0 then atPC sg 0x34dc else atPC sg 0x32d8):=by
      have eq:(j.val+1=12)↔k=0:=by change (i+1=12)↔k=0;omega
      simpa only [eq] using uc
    obtain ⟨t,a,b,rest,next,fee,done,rr,r2,tr,outputs,keep⟩:=ih (i+1) (by omega) u jump ur num
    have costBound:=fee_bound d j
    have payment:rowFees (k+1)=rowFee i+rowFees k:=by rw[rowFees,show 12-(k+1)=i by omega]
    refine ⟨_,_,_,first.trans rest,by omega,?_,done,rr,r1.trans r2 (by decide) (by decide),tr,?_,?_⟩
    · change 167+cost d j≤rowFee i at costBound
      rw[payment];omega
    · intro l hl
      by_cases eq:l.val=i
      · have same:l=j:=Fin.ext eq
        subst l
        have ne (z : Fin 12) (hz : i+1 ≤ z.val) : z ≠ j := by
          intro eq
          have bad : i+1 ≤ j.val := eq ▸ hz
          exact Nat.not_succ_le_self i bad
        refine ⟨?_,?_⟩
        · rw [keep];exact lf
          intro z hz;exact (disjoint_row sg z j (ne z hz)).1
        · intro c;rw [keep];exact dg c
          intro z hz;exact (disjoint_row sg z j (ne z hz)).2 c
      · exact outputs l (by omega)
    · intro v hz
      exact (keep v (fun z hz'=>hz z (by omega))).trans (far v (hz j le_rfl))

theorem twelve (sg:Bool) (x:BitVec 256) (d:Decoded) (hit:decode x=some d) (s:MachineState)
    (pc:s.pc=atPC sg 0x32d8) (env:Invariant sg x d s) (reg:s.getReg .x12=0#64) :
    ∃ (t:MachineState) (st cyc:Nat),Steps (image sg) s st cyc t ∧ st≤cyc ∧ cyc≤6551 ∧
      t.pc=atPC sg 0x34dc ∧ t.getReg .x12=12#64 ∧ RegsPreserved rowClobbers s t ∧ Invariant sg x d t ∧
      (∀j:Fin 12,Written sg d t j) ∧ ∀a,(∀j:Fin 12,outsideRow sg j a) → t.getByte a=s.getByte a :=by
  obtain ⟨t,n,c,path,bill,small,done,row,fr,after,made,untouched⟩:=run_tail sg x d hit 12 0 rfl s pc env reg
  exact ⟨t,n,c,path,bill,small.trans (by decide +kernel),done,row,fr,after,fun j=>made j (Nat.zero_le _),
    fun a outside=>untouched a (fun j _=>outside j)⟩
#print axioms twelve
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end

section
namespace ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 WotsRank.Machine F5_2871.Machine.Base F5_2871.Machine.Rv RomParams CdfProbe F5Caps2833.Address Columns
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
def saveVFWords : List (BitVec 32) := [0xf9010113#32, 0x06113423#32, 0x06813023#32, 0x04913c23#32, 0x05213823#32, 0x05313423#32, 0x05413023#32, 0x03513c23#32, 0x03613823#32, 0x03713423#32, 0x03813023#32, 0x01913c23#32, 0x01a13823#32, 0x01b13423#32]
theorem saveVFCode : CodeAt verifyImage 0x3194#64 saveVFWords :=
  Verify.Code.codeAt 2149 _ (by decide) (by decide +kernel)
shrincs_block saveVFSym := symRun {noAlias:=true} saveVFWords 0x3194#64 15
def saveSGWords : List (BitVec 32) := [0xf9010113#32, 0x06113423#32, 0x06813023#32, 0x04913c23#32, 0x05213823#32, 0x05313423#32, 0x05413023#32, 0x03513c23#32, 0x03613823#32, 0x03713423#32, 0x03813023#32, 0x01913c23#32, 0x01a13823#32, 0x01b13423#32]
theorem saveSGCode : CodeAt signImage 0x4078#64 saveSGWords :=
  Signer.Code.codeAt 3102 _ (by decide) (by decide +kernel)
shrincs_block saveSGSym := symRun {noAlias:=true} saveSGWords 0x4078#64 15
abbrev saveResult (sg:Bool):=if sg then saveSGSym.res else saveVFSym.res
abbrev saveState (sg:Bool) (s:MachineState):=(saveResult sg).toState s
def restoreVFWords : List (BitVec 32) := [0x00000613#32, 0x00060513#32, 0x06813083#32, 0x06013403#32, 0x05813483#32, 0x05013903#32, 0x04813983#32, 0x04013a03#32, 0x03813a83#32, 0x03013b03#32, 0x02813b83#32, 0x02013c03#32, 0x01813c83#32, 0x01013d03#32, 0x00813d83#32, 0x07010113#32, 0x00008067#32]
theorem restoreVFCode : CodeAt verifyImage 0x34dc#64 restoreVFWords :=
  Verify.Code.codeAt 2359 _ (by decide) (by decide +kernel)
shrincs_block restoreVFSym := symRun {noAlias:=true} restoreVFWords 0x34dc#64 18
def restoreSGWords : List (BitVec 32) := [0x00000613#32, 0x00060513#32, 0x06813083#32, 0x06013403#32, 0x05813483#32, 0x05013903#32, 0x04813983#32, 0x04013a03#32, 0x03813a83#32, 0x03013b03#32, 0x02813b83#32, 0x02013c03#32, 0x01813c83#32, 0x01013d03#32, 0x00813d83#32, 0x07010113#32, 0x00008067#32]
theorem restoreSGCode : CodeAt signImage 0x43c0#64 restoreSGWords :=
  Signer.Code.codeAt 3312 _ (by decide) (by decide +kernel)
shrincs_block restoreSGSym := symRun {noAlias:=true} restoreSGWords 0x43c0#64 18
abbrev restoreResult (sg:Bool):=if sg then restoreSGSym.res else restoreVFSym.res
abbrev restoreState (sg:Bool) (s:MachineState):=(restoreResult sg).toState s

def entryStack (sg:Bool):Word:=if sg then 0xdffe30 else 0xdffe20
def returnAt (sg:Bool):Word:=if sg then 0x3648 else 0x2930
def slot (sg:Bool) (i:Fin 13):Word:=entryStack sg-.ofNat 64 (8*(i.val+1))
def Snapshot (sg:Bool) (initial t:MachineState) := ∀i:Fin 13,t.getMem (slot sg i)=initial.getReg (slotReg i)

theorem save_call (sg:Bool) (s:MachineState) (pc:s.pc=atPC sg 0x3194) (sp:s.getReg .x2=entryStack sg) :
    let t:=saveState sg s
    Steps (image sg) s 14 14 t ∧ t.pc=atPC sg 0x31cc ∧ t.getReg .x2=stackAt sg ∧ RegsPreserved [.x2] s t ∧
    Snapshot sg s t ∧ MemEqOutside [((stackAt sg).toNat+8,(entryStack sg).toNat)] s t :=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · cases sg
    · exact symRun_sound saveVFSym saveVFCode s pc (stackValid_sound s _ sp _ (by decide +kernel))
    · exact symRun_sound saveSGSym saveSGCode s pc (stackValid_sound s _ sp _ (by decide +kernel))
  · cases sg <;>rfl
  · cases sg <;>simp [saveState,saveResult,Result.toState,SymState.toState_getReg,saveVFSym.res,saveSGSym.res,RegFile.get,E.eval,BinOp.eval,sp,stackAt,entryStack]
  · cases sg
    · exact SymState.regsPreserved (st:=saveVFSym.res.st) (by decide) s _
    · exact SymState.regsPreserved (st:=saveSGSym.res.st) (by decide) s _
  · have cert:∀(b:Bool)(i:Fin 13),savedAt (entryStack b) (slot b i) (saveResult b).st.mem=some (slotReg i):=by decide +kernel
    exact fun i=>savedAt_sound s _ _ sp _ _ (cert sg i)
  · cases sg
    · exact stack_frame s saveVFSym.res.st _ _ sp _ _ (by decide +kernel)
    · exact stack_frame s saveSGSym.res.st _ _ sp _ _ (by decide +kernel)
theorem restore_call (sg:Bool) (initial s:MachineState) (pc:s.pc=atPC sg 0x34dc) (sp:s.getReg .x2=stackAt sg)
    (link:initial.getReg .x1=returnAt sg) (saved:Snapshot sg initial s) :
    let t:=restoreState sg s
    Steps (image sg) s 17 17 t ∧ t.pc=returnAt sg ∧ t.getReg .x2=entryStack sg ∧ t.getReg .x10=0#64 ∧
    (∀a,t.getMem a=s.getMem a) ∧ ∀i:Fin 13,t.getReg (slotReg i)=initial.getReg (slotReg i) :=by
  have ra:s.getMem (slot sg 0)=returnAt sg:=(saved 0).trans link
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · cases sg
    · exact symRun_sound restoreVFSym restoreVFCode s pc (stackValid_sound s _ sp _ (by decide +kernel))
    · exact symRun_sound restoreSGSym restoreSGCode s pc (stackValid_sound s _ sp _ (by decide +kernel))
  · cases sg
    · change s.getMem 0xdffe18#64=0x2930#64 at ra
      simp [restoreState,restoreResult,Result.toState_pc,restoreVFSym.res,E.eval,BinOp.eval,sp,stackAt,returnAt,ra]
    · change s.getMem 0xdffe28#64=0x3648#64 at ra
      simp [restoreState,restoreResult,Result.toState_pc,restoreSGSym.res,E.eval,BinOp.eval,sp,stackAt,returnAt,ra]
  · cases sg <;>simp [restoreState,restoreResult,Result.toState,SymState.toState_getReg,restoreVFSym.res,restoreSGSym.res,RegFile.get,E.eval,BinOp.eval,sp,stackAt,entryStack]
  · cases sg <;>rfl
  · cases sg <;>exact fun _=>rfl
  · have cert:∀(b:Bool)(i:Fin 13),restoredFrom (stackAt b) ((restoreResult b).st.regs.get (slotReg i))=some (slot b i):=by decide +kernel
    intro i
    rw [←saved i]
    simp only [restoreState,Result.toState,SymState.toState_getReg]
    exact restoredFrom_sound s _ sp _ _ (cert sg i)
#print axioms save_call
#print axioms restore_call
end ShrincsGolfCandidate.Caps2833.Forest.Physical.RowScalar
end
