import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtTip
import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtStore
namespace ShrincsGolfCandidate.Sparse2928.SignHtEnds
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk
open _root_.Sparse2928.Digits
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

def length (l : Fin 4):Fin 71 := ⟨htW l-1,by revert l;decide +kernel⟩
def count (l : Fin 4):Fin 23 := ⟨htL l,by revert l;decide +kernel⟩
def asDigit {l:Fin 4} (j : Fin (htL l)):Fin 22 := ⟨j.val,by
  have bound:htL l≤22:=by clear j;revert l;decide +kernel
  exact lt_of_lt_of_le j.isLt bound⟩
def atWord (j:Nat) (k:Fin 3) := SignHtStore.slot j+W (8*k.val)
def regHeld (r:Reg) := SignHtSeedHead.holds r ∧ r ≠ .x20
def protectedMem (a:Word) := SignHtSeedDraw.protectedMem a ∧ (a.toNat<0xff7a58 ∨ 0xff7c98≤a.toNat)
def arms (ans:Tape) (i:Nat) (sk:SecretKey) (l:Fin 4) (leaf:Nat) (ds:Fin (htL l)→Fin 71) (hit:Bool) (tree:Word) (d:Fin (htL l)) :=
  SignHtTip.words ans (i+(1+(length l).val)*d.val) sk l leaf (asDigit d) (length l) (ds d) hit tree

def zero (l:Fin 4): Fin (htL l):=⟨0,by revert l;decide +kernel⟩
def resultSlot {l :Fin 4} (j:Fin (htL l)) := SignHtSeedLoad.index l (asDigit j)

structure Row (s t:MachineState) (l:Fin 4) (v:Fin (htL l)→Node129×Option Node129) (n:Nat) : Prop where
  pc:t.pc=SignHtStore.next n (htL l)
  digit:t.getReg .x20=W n
  regs (r:Reg):regHeld r→t.getReg r=s.getReg r
  mem (a:Word):protectedMem a → (∀ d:Fin (htL l),d.val<n→nonlane a (resultSlot d)) → t.getMem a=s.getMem a
  tips (d:Fin (htL l)):d.val<n→∀ k:Fin 3,t.getMem (atWord d.val k)=which (v d).1 k
  opened (d:Fin (htL l)):d.val<n→∀ k:Fin 3,t.getMem (lane (resultSlot d) k)=
    match (v d).2 with | none=>s.getMem (lane (resultSlot d) k) | some x=>which x k

theorem laneNat (i:Fin 180) (k:Fin 3) : (lane i k).toNat=0xffe178+24*i.val+8*k.val :=by
  unfold lane;rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt];have := i.isLt;have := k.isLt;omega
theorem atNat (d:Fin 22) (k:Fin 3) : (atWord d.val k).toNat=0xff7a58+24*d.val+8*k.val :=by
  unfold atWord SignHtStore.slot; simp only [BitVec.toNat_add,BitVec.toNat_ofNat];have := d.isLt;have := k.isLt;omega

theorem protectedLane (d:Fin 180) (k:Fin 3):protectedMem (lane d k):=by
  unfold protectedMem SignHtSeedDraw.protectedMem;rw [laneNat];exact ⟨⟨Or.inr (by dsimp [src];omega),Or.inr (by dsimp [dst];omega)⟩,Or.inr (by omega)⟩
theorem inputLane (d:Fin 22) (k:Fin 3):SignHtSeedDraw.protectedMem (atWord d.val k):=by
  unfold SignHtSeedDraw.protectedMem;rw [atNat];have := d.isLt;have := k.isLt;exact ⟨Or.inl (by dsimp [src];omega),Or.inl (by dsimp [dst];omega)⟩
theorem splitSaved {l:Fin 4} (d e:Fin (htL l)) (k:Fin 3) (ne:d≠e):nonlane (lane (resultSlot d) k) (resultSlot e) :=by
  intro p eq;have val:=congrArg BitVec.toNat eq;rw [laneNat,laneNat] at val
  change 0xffe178+24*(SignTreeEntry.cursor l+d.val)+8*k.val=0xffe178+24*(SignTreeEntry.cursor l+e.val)+8*p.val at val
  have := k.isLt;have:=p.isLt;apply ne;apply Fin.ext;omega
theorem splitWork (d e:Fin 22) (k p:Fin 3) (ne:d≠e):atWord d.val k≠atWord e.val p:=by
  intro h;have eq:=congrArg BitVec.toNat h;rw [atNat,atNat] at eq;have:=k.isLt;have:=p.isLt;apply ne;apply Fin.ext;omega
theorem aboveWork (a:Word) (out:a.toNat<0xff7a58 ∨ 0xff7c98≤a.toNat) (d:Fin 22) (k:Fin 3) : a≠atWord d.val k:=by
  intro eq;rw [eq,atNat] at out;have:=d.isLt;have:=k.isLt;omega
theorem beforeResult (a:Word) (hi:a.toNat<0xffe178) (d:Fin 180) : nonlane a d :=by
  intro k eq;rw [eq,laneNat] at hi;omega
theorem workVS (d:Fin 22) (k:Fin 3): (atWord d.val k).toNat<0xffe178 :=by rw [atNat];have:=d.isLt;have:=k.isLt;omega

theorem inherited {s t l v n} (row:Row s t l v n) (a:Word) (hold:protectedMem a) (bound:a.toNat<0xffe178) :
    t.getMem a=s.getMem a := row.mem a hold (fun d _=>beforeResult a bound (resultSlot d))

structure Config (s:MachineState) (sk:SecretKey) (l:Fin 4) (leaf:Nat) (ds:Fin (htL l)→Fin 71) (hit:Bool) (tree:Word) : Prop where
  base : SignHtTip.Input s sk l leaf (0:Fin 22) (length l) (ds (zero l)) hit tree
  words (d:Fin (htL l)):s.getWord32 (SignHtSeedChoice.loc d.val)=(W (ds d).val).truncate 32
  limit :s.getReg .x27=W (htL l)
  pc:s.pc=0x239c
  initial:s.getReg .x20=0

end ShrincsGolfCandidate.Sparse2928.SignHtEnds
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtEnds.inherited
