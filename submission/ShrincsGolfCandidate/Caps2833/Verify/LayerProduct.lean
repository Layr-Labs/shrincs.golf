import ShrincsGolfCandidate.Caps2833.Verify.DigitStore
import ShrincsGolfCandidate.Caps2833.Verify.ForestOuterSlots
import ShrincsGolfCandidate.Caps2833.WireNativeCompare
import ShrincsGolfCandidate.Caps2833.Verify.HtOracle
import ShrincsGolfCandidate.Caps2833.Forest.VerifyABI
import ShrincsGolfCandidate.Caps2833.Logical.Digits

set_option Elab.async false

section
namespace ShrincsGolfCandidate.Caps2833.Verify.LayerProduct
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Block Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
open WotsRank.Machine
set_option autoImplicit false
set_option maxHeartbeats 600000
abbrev sp:Word:=0xdffe70#64
def ptr (s:MachineState) : Word :=
  (s.getReg .x30 <<< 4)+(BinOp.w .add).eval (s.getReg .x31) 0xfffffffffffffba0#64
private theorem addresses (l:Fin 4) :
  let a:Word:=(BitVec.ofNat 64 l.val<<<4)+(BinOp.w .add).eval 0x12000#64 0xfffffffffffffba0#64
  a=.ofNat 64 (0x11000+2976+16*l.val) ∧ a+8#64=.ofNat 64 (0x11000+2984+16*l.val) ∧
  accessValid a 8=true ∧ accessValid (a+8#64) 8=true := by fin_cases l <;>decide +kernel

structure Input (s:MachineState) (r:Bool) (m:Wire.Material) (l:Fin 4) (carry:Nat) : Prop where
  layer:s.getReg .x30=.ofNat 64 l.val
  table:s.getReg .x31=0x12000#64
  radix:s.getReg .x14=.ofNat 64 (params r l.val).divisor
  accumulated:s.getReg .x13=.ofNat 64 carry
  stack:s.getReg .x2=sp
  maxword:s.getMem (sp+16#64)=SiblingGuard.limit
  material:Wire.RV.outputAt s r m

private theorem little (q:Nat) (fit:q<2^128) : pairNat (.ofNat 64 q) (.ofNat 64 (q/2^64))=q := by
  simp only [pairNat,BitVec.toNat_ofNat];omega

theorem run (s:MachineState) (p:s.pc=0x178c#64) (r:Bool) (m:Wire.Material) (l:Fin 4)
    (raw:Wire.Raw) (decoded:Wire.decode r raw=some m) (carry:Nat)
    (small:carry<(params r l.val).divisor) (env:Input s r m l carry) :
    let t:=b17bc (b178c s)
    let target:=(layerNodes r m l).quotient*(params r l.val).divisor+carry
    Steps verifyImage s 18 27 t ∧ pairNat (t.getReg .x19) (t.getReg .x9)=target ∧
    t.pc=(if MerkleSize≤target then 0x1a2c#64 else 0x17d4#64) ∧ (∀a,t.getMem a=s.getMem a) := by
  let D:=(params r l.val).divisor
  let q:=(layerNodes r m l).quotient
  let lo:Word:=.ofNat 64 q
  let hi:Word:=.ofNat 64 (q/2^64)
  have Dwire:Wire.divisor r (reverseFour l).val=D:=by cases r <;>fin_cases l <;>rfl
  have fit:q*D+carry<2^128:=by
    have H:=Wire.reconstructed_room decoded (reverseFour l) carry (by rw [Dwire];exact small)
    rwa [Dwire] at H
  have dbound:0<D ∧ D≤65536:=by cases r <;>fin_cases l <;>decide +kernel
  have qfit:q<2^128:=by
    have ord:q≤q*D:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left q dbound.1
    omega
  have limb:pairNat lo hi=q:=little _ qfit
  have dr:(BitVec.ofNat 64 D).toNat=D:=Nat.mod_eq_of_lt (by omega)
  have cr:(BitVec.ofNat 64 carry).toNat=carry:=Nat.mod_eq_of_lt (by omega)
  obtain ⟨a0,a1,ok0,ok1⟩:=addresses l
  obtain ⟨read0,read1,_⟩:=MaterialView.metadata s r m l env.material
  have loMem:s.getMem (ptr s)=lo:=by rw [ptr,env.table,env.layer,a0];exact read0
  have hiMem:s.getMem (ptr s+8#64)=hi:=by rw [ptr,env.table,env.layer,a1];exact read1
  have valid:b178cSym.res.obligs s:=by
    simp only [Result.obligs,b178cSym.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,BinOp.eval,env.layer,env.table]
    fin_cases l <;>decide +kernel
  let u:=b178c s
  have loReg:u.getReg .x14=lo*.ofNat 64 D:=by
    change s.getMem (ptr s)*SiblingGuard.zero32 (s.getReg .x14)=_
    rw [loMem,env.radix,SiblingGuard.zero32_nat _ (by omega)]
  have hiReg:u.getReg .x16=rv64_mulhu lo (.ofNat 64 D)+hi*.ofNat 64 D:=by
    change rv64_mulhu (s.getMem (ptr s)) (SiblingGuard.zero32 (s.getReg .x14))+
      s.getMem (ptr s+8#64)*SiblingGuard.zero32 (s.getReg .x14)=_
    rw [loMem,hiMem,env.radix,SiblingGuard.zero32_nat _ (by omega)]
  have acc:u.getReg .x13 >>> 32=.ofNat 64 carry:=by
    change SiblingGuard.zero32 (s.getReg .x13)=_
    rw [env.accumulated,SiblingGuard.zero32_nat _ (by omega)]
  obtain ⟨g,value,branch,frame⟩:=SiblingGuard.finish u rfl env.stack env.maxword lo hi (.ofNat 64 D)
      (.ofNat 64 carry) loReg hiReg acc (by rwa [limb,dr,cr])
  rw [limb,dr,cr] at value branch
  exact ⟨(b178c_steps s p valid).trans g,value,branch,frame⟩

#check run
end ShrincsGolfCandidate.Caps2833.Verify.LayerProduct
end

section
namespace ShrincsGolfCandidate.Caps2833.Verify.OracleProgram
open ShrincsGolf Logical F5Caps2833 OracleComp OracleSpec
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def program (pk : PublicKey) (msg : Message) (raw : Wire.Raw) : OracleComp HashSpec Bool := do
  let some f ← Forest.verifyForestM raw msg | return false
  let some root ← HtOracle.verify f.decoded.position f.claim (htNodes f.decoded.route f.material) | return false
  return BitVec.ofNat 128 (project 112 root) == pk

theorem verify_eval (h : Hash) (pk : PublicKey) (msg : Message) (raw : Wire.Raw) :
   evalWithAnswerFn h (program pk msg raw)=Logical.verify h pk msg raw := by
  have some_bind {α β : Type} (x : α) (f : α→Option β) : (some x >>= f)=f x:=rfl
  have option_pure {α : Type} (x : α) : (pure x : Option α)=some x:=rfl
  simp only [program,evalWithAnswerFn_bind,Forest.verifyForest_eval,Logical.verify,Logical.check,
    Forest.verifyForest,Wire.saltOf,some_bind]
  cases hd : Forest.decode (h (Forest.hmsgQuery (Wire.readSalt (Wire.readPlane raw)) msg)) with
  | none=>rfl
  | some d=>
    simp only [some_bind]
    cases hm:Wire.decode d.route raw with
    | none=>rfl
    | some m=>
      simp only [some_bind,option_pure,evalWithAnswerFn_bind,HtOracle.verify_eval]
      cases hr:htVerify h d.position (Forest.verify h d (forestNodes d.route m)) (htNodes d.route m) <;>rfl

#print axioms verify_eval
end ShrincsGolfCandidate.Caps2833.Verify.OracleProgram
end
