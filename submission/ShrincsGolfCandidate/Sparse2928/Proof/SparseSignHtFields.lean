import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtTyped
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtReturn
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtMerkleStart
namespace ShrincsGolfCandidate.Sparse2928.SignHtResult
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxRecDepth 14000
set_option maxHeartbeats 800000
def external(a:Word):=a.toNat<0xff7960 ∨ 0xffdee0≤a.toNat
def keep (l:Fin 4) (a:Word):Prop:=external a ∧ SignHtReturn.outside a ∧
  (∀ d:Fin (htL l),nonlane a (SignHtEnds.resultSlot d)) ∧ (∀ h:Fin 10,h.val<htH l→nonlane a (SignHtAuth.field l h))

theorem physical (l:Fin 4):0<htN l ∧ htN l≤1024 ∧ htH l≤10 ∧ htN l=2^(htH l) ∧
    SignHtReduce.offset l (htH l)=htN l-1 :=by revert l;decide +kernel

theorem leafArea(a:Word) (bounds:a.toNat<0xff7960 ∨ 0xffde78≤a.toNat):SignHtLeaves.heldMem a:=by
  unfold SignHtLeaves.heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area
  have no(x:Word)(lo:0xff7960≤x.toNat)(hi:x.toNat<0xffde78):a≠x:=by intro eq;subst a;omega
  exact ⟨⟨by dsimp [src];omega,by dsimp [dst];omega,by omega,no _ (by decide) (by decide),no _ (by decide) (by decide)⟩,by omega⟩
theorem crownArea(a:Word) (bounds:a.toNat<0xff7960 ∨ 0xffde78≤a.toNat):SignHtPairRound.preserved a:=by
  unfold SignHtPairRound.preserved SignHtPairHash.area;repeat' constructor <;> omega
theorem savedRange(i:Fin 13):0xffde78≤(SignHtReturn.spills.getD i.val 0).toNat ∧ (SignHtReturn.spills.getD i.val 0).toNat<0xffe178:=by
  revert i;decide +kernel
theorem before(a:Word)(low:a.toNat<0xffe178)(i:Fin 180):nonlane a i:=by
  intro k eq;rw [eq,SignHtReduce.sigNat] at low;omega

theorem auth_ne (l:Fin 4) (d:Fin (htL l)) (j:Fin 10) (hj:j.val<htH l):SignHtEnds.resultSlot d≠SignHtAuth.field l j:=by
  revert l d j;decide +kernel
theorem noRoot (i:Fin 180)(j:Fin 3):SignHtReturn.outside (lane i j):=by
  unfold SignHtReturn.outside;rw [SignHtReduce.sigNat];omega
theorem merkleSaved {s t:MachineState} {l:Fin 4} {tg:Fin 1024} {roots opens n}
    (p:SignHtLeaves.Row s t l tg roots opens n) (m:SignHtLevels.Saved s l tg): SignHtLevels.Saved t l tg:=by
  have M(a:Word)(safe:SignHtLeaves.heldMem a)(lo:a.toNat<0xffe178):t.getMem a=s.getMem a:=p.mem a safe (fun d=>before a lo _)
  constructor
  all_goals first
    | exact (M _ (by unfold SignHtLeaves.heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans m.dest
    | exact (M _ (by unfold SignHtLeaves.heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans m.target
    | exact (M _ (by unfold SignHtLeaves.heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans m.height
    | exact (M _ (by unfold SignHtLeaves.heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans m.count
    | exact (M _ (by unfold SignHtLeaves.heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans m.slots
    | exact (M _ (by unfold SignHtLeaves.heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans m.tag

theorem extendPlane {s t:MachineState} (h:Hash) (atCall:Nat) (sk:SecretKey) (l:Fin 4) (tg:Fin 1024)
    (tree:Word) (ds:Fin (htL l)→Fin 71) (p:SignHtLeaves.Row s t l tg (SignHtLeaves.leafAt (fun _=>h) atCall sk l tg tree ds)
      (SignHtLeaves.openedAt (fun _=>h) atCall sk l tg tree ds) (htN l)):
    SignHtReduce.Nodes t (htN l) (SignHtMeaning.leaves h sk l tree):=by
  intro i hi k;let j:Fin 1024:=⟨i,lt_of_lt_of_le hi (physical l).2.1⟩
  have eq:=SignHtMeaning.leaf h atCall sk l tg j tree ds
  have raw:=congrArg (fun v:Node129=>(v.1,v.2.1)) eq
  change SignHtLeaves.leafAt (fun _=>h) atCall sk l tg tree ds j=SignHtMeaning.leaves h sk l tree i at raw
  exact (p.root j hi k).trans (congrArg (fun v=>SignHtLeafRound.limb v k) raw)

theorem fixedRow (h:Hash) (k:Nat) (l:Fin 4) (tree:Word) (seed:Nat→Node) (n:Nat)(j:Nat):
    SignHtReduce.parentRow (fun _=>h) k l tree seed n j=SignHtReduce.parentRow (fun _=>h) 0 l tree seed n j:=by
  induction n generalizing j with
  | zero=>rfl
  | succ d ih=>simp only [SignHtReduce.parentRow,SignHtPairRound.combine];rw [ih (2*j),ih (2*j+1)]
end ShrincsGolfCandidate.Sparse2928.SignHtResult
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtResult.extendPlane
