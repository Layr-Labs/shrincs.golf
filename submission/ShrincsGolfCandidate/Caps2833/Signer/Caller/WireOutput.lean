import ShrincsGolfCandidate.Caps2833.Signer.Caller.AdvanceABI
import ShrincsGolfCandidate.Caps2833.Signer.CopyRegisters
import ShrincsGolfCandidate.Caps2833.WireLimb

set_option Elab.async false
namespace ShrincsGolfCandidate.Caps2833.Signer.Caller.WireOutput
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Logical F5Caps2833
open ShrincsGolfCandidate.F5_2871.Machine.Rv ShrincsGolfCandidate.F5_2871.Machine.Base
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 8192
private def validSlot (r : Bool) (i : Fin 172) : Logical.Segment → Prop
 | .forest j=>j<52+r.toNat ∧ Wire.RV.slot r i.val=0x190000+24*j ∧ Wire.RV.shift r i.val=(if j<50 then 14 else 13)
 | .chain l j=> l<4 ∧ j<(params r l).len ∧ Wire.RV.slot r i.val=0x11000+24*(chainBase r l+j) ∧ Wire.RV.shift r i.val=1
 | .outer l j=> l<4 ∧ j<(params r l).height-1 ∧ Wire.RV.slot r i.val=0x11c00+24*(outerBase l+j) ∧ Wire.RV.shift r i.val=0
private instance (r : Bool) (i : Fin 172) (g : Segment) : Decidable (validSlot r i g) := by cases g <;> unfold validSlot <;> infer_instance
theorem offsets (r : Bool) (l : Fin 4) : CopyDigit.countBase r l=chainBase r l.val ∧ Heap.firstSlot r l-l.val=outerBase l.val := by decide +revert +kernel
private theorem geometry (r : Bool) (i : Fin 172) : validSlot r i (locate r i.val) := by decide +revert +kernel
theorem halves (v : Nat) (k : Nat) (width : k=0 ∨ k=1 ∨ k=13 ∨ k=14) :
    v/2^64%2^48+(v/Wire.nodeBase%2^k)*2^48=v/2^64%2^(48+k) ∧
    v/Wire.nodeBase/2^k=v/2^(112+k) := by
  rcases width with rfl|rfl|rfl|rfl <;> norm_num [Wire.nodeBase,Nat.div_div_eq_div_mul] <;> omega
private theorem shape (s : MachineState) (r : Bool) (i : Fin 172) (v a w : Nat)
    (addr : Wire.RV.slot r i.val=a) (shift : Wire.RV.shift r i.val=w) (width : w=0 ∨ w=1 ∨ w=13 ∨ w=14)
    (yes : (s.getMem (word a),s.getMem (word a+8),s.getMem (word a+16))=
      (word v,word (v/2^64%2^(48+w)),word (v/2^(112+w)))) : Wire.RV.nodeAt s r i.val v := by
  obtain ⟨mid,top⟩:=halves v w width
  simp only [Wire.RV.nodeAt,Wire.RV.atWord,addr,shift,mid,top]
  have aq(n:Nat) : BitVec.ofNat 64 (a+n)=word a+word n:=BitVec.ofNat_add _ _
  rw [aq 8,aq 16]
  exact ⟨congrArg Prod.fst yes,congrArg (fun z=>z.2.1) yes,congrArg (fun z=>z.2.2) yes⟩
structure LayerAt (s : MachineState) (p : Logical.Position) (k : Fin 4) (o : Opening) : Prop where
 chains : CopyDigit.selectedAt s (CopyDigit.countBase (route p) k) o.chains
 outer : Advance.stored s p k o.outer
 chainLength : o.chains.length=(params (route p) k.val).len
 outerLength : o.outer.length=(params (route p) k.val).height-1
 quotient0 : s.getMem (word (0x11ba0+16*k.val))=word o.quotient
 quotient1 : s.getMem (word (0x11ba8+16*k.val))=word (o.quotient/2^64)
 counter : s.getMem (Advance.counterAddr k)=word o.counter
theorem physical_output (s : MachineState) (f : Forest.Signed) (ht : HT)
    (routeOK : f.decode.route=route f.decode.position) (forest : ForestMaterial s f)
    (layer : ∀k:Fin 4,LayerAt s f.decode.position k (ht.atLayer k.val)) :
    Wire.RV.outputAt s f.decode.route (material f.decode.route f.salt f.openings ht) := by
  let r:=f.decode.route
  constructor
  · intro i
    have gg:=geometry r i
    change Wire.RV.nodeAt s r i.val ((material r f.salt f.openings ht).nodes i)
    cases eq : locate r i.val with
    | forest j=>
      rw [eq] at gg
      obtain ⟨size,addr,sh⟩:=gg
      simp only [material,eq,Wire.atN,dif_pos size]
      have h:=forest.opened ⟨j,size⟩
      by_cases small:j<50
      · rw [if_pos small] at sh;apply shape s r i _ _ 14 addr sh (by decide)
        simp only [forestOpenedAt,small,if_true,if_false,wordAt] at h
        have aa(n:Nat):BitVec.ofNat 64 (0x190000+24*j+n)=word (0x190000+24*j)+word n:=BitVec.ofNat_add _ _
        obtain ⟨lo,mid,hi⟩:=h
        rw [aa 8] at mid;rw [aa 16] at hi
        exact Prod.ext lo (Prod.ext mid hi)
      · rw [if_neg small] at sh;apply shape s r i _ _ 13 addr sh (by decide)
        simp only [forestOpenedAt,small,if_true,if_false,wordAt] at h
        have aa(n:Nat):BitVec.ofNat 64 (0x190000+24*j+n)=word (0x190000+24*j)+word n:=BitVec.ofNat_add _ _
        obtain ⟨lo,mid,hi⟩:=h
        rw [aa 8] at mid;rw [aa 16] at hi
        exact Prod.ext lo (Prod.ext mid hi)
    | chain l j=>
      rw [eq] at gg;obtain ⟨hl,hj,addr,sh⟩:=gg
      let k:Fin 4:=⟨l,hl⟩
      have m:=layer k
      have bound:j<(ht.atLayer l).chains.length:=by rw [m.chainLength,←routeOK];exact hj
      simp only [material,eq,List.getElem?_eq_getElem bound,Option.getD_some]
      apply shape s r i _ _ 1 addr sh (by decide)
      have q:=m.chains ⟨j,bound⟩
      rw [(offsets (route f.decode.position) k).1,←routeOK] at q
      exact q
    | outer l j=>
      rw [eq] at gg;obtain ⟨hl,hj,addr,sh⟩:=gg
      let k:Fin 4:=⟨l,hl⟩
      have m:=layer k
      have bound:j<(ht.atLayer l).outer.length:=by rw [m.outerLength,←routeOK];exact hj
      simp only [material,eq,List.getElem?_eq_getElem bound,Option.getD_some]
      apply shape s r i _ _ 0 addr sh (by decide)
      have q:=m.outer ⟨j,bound⟩
      change (s.getMem _,s.getMem (_+8),s.getMem (_+16))=_ at q
      simp only [Advance.dest,Advance.first,(offsets (route f.decode.position) k).2,Heap.merkleValue] at q
      exact q
  · intro i
    have m:=layer (reverseFour i)
    exact ⟨m.quotient0,m.quotient1,m.counter⟩
#print axioms physical_output
end ShrincsGolfCandidate.Caps2833.Signer.Caller.WireOutput
