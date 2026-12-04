import ShrincsGolfCandidate.Sparse2928.Proof.SparseSignHtLeafRound
namespace ShrincsGolfCandidate.Sparse2928.SignHtLeaves
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests SignHtWalk SignHtLeafRound
open _root_.Sparse2928.Digits
set_option maxHeartbeats 900000
set_option maxRecDepth 18000

def heldMem (a:Word):=SignHtLeafRound.protectedMem a ∧ (a.toNat<0xff7c98 ∨ 0xffdc98≤a.toNat)
def startAt (n:Nat) (l:Fin 4) (i:Nat):=n+(digitsCost l+1)*i
def leafAt (ans:Tape) (n:Nat) (sk:SecretKey) (l:Fin 4) (tg:Fin 1024) (tree:Word) (ds:Fin (htL l)→Fin 71) (i:Fin 1024) :=
  leafOn ans (startAt n l i.val) sk l i tg tree ds
def openedAt (ans:Tape) (n:Nat) (sk:SecretKey) (l:Fin 4) (tg:Fin 1024) (tree:Word) (ds:Fin (htL l)→Fin 71) (j:Fin (htL l)) :=
  (SignHtEnds.arms ans (startAt n l tg.val) sk l tg.val ds true tree j).2

structure Row (s t:MachineState) (l:Fin 4) (tg:Fin 1024) (roots:Fin 1024→Node) (opens:Fin (htL l)→Option Node129) (n:Nat):Prop where
  pc:t.pc=SignHtLeafStore.next l n
  count:t.getReg .x9=W (htL l)
  index:t.getReg .x18=W n
  regs (r:Reg):SignHtLeafStart.held r→t.getReg r=s.getReg r
  mem (a:Word):heldMem a→(∀ j:Fin (htL l),nonlane a (SignHtEnds.resultSlot j))→t.getMem a=s.getMem a
  root (i:Fin 1024):i.val<n→∀ k:Fin 3,t.getMem (outputAt i k)=limb (roots i) k
  opened (j:Fin (htL l)) (k:Fin 3): t.getMem (lane (SignHtEnds.resultSlot j) k)=
    match (if tg.val<n then opens j else none) with | none=>s.getMem (lane (SignHtEnds.resultSlot j) k) | some x=>which x k

theorem untouched (ans:Tape) (n l i j:Nat) (addr:Word) (step:Nat) (x:Node129) (fuel:Nat):
    (iterate ans n l i j 0 addr step x fuel).2=none :=by
  induction fuel generalizing step n x with
  | zero=>simp [iterate,selection]
  | succ a ih=>simp [iterate,ih,selection]

theorem config {s t:MachineState} {sk:SecretKey} {l:Fin 4} {tg:Fin 1024} {tree:Word} {ds:Fin (htL l)→Fin 71} {roots opens n}
    (cfg:Config s sk l tg tree ds) (p:Row s t l tg roots opens n):Config t sk l tg tree ds:=by
  have M(a:Word) (ok:heldMem a) (lo:a.toNat<0xffe178): t.getMem a=s.getMem a:=
    p.mem a ok (fun _=>SignHtEnds.beforeResult _ lo _)
  constructor
  · exact (p.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.stack
  · exact (p.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.one
  · exact (p.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.treeReg
  · exact (p.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.sub
  · exact (p.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.steps
  · exact (p.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.buf
  · exact (p.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.pad
  · exact (p.regs _ (by unfold SignHtLeafStart.held;decide)).trans cfg.limit
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.base
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.enabled
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.selected
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.layer
  · intro j;apply (M _ ?_ ?_).trans (cfg.treeBytes j)
    · unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;clear * - j;revert j;decide +kernel
    · clear * - j;revert j;decide +kernel
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.secret
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.low
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.high
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.mask
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.save
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.ptr
  · intro j;apply Eq.trans _ (cfg.words j)
    apply congrArg (fun w=>extractWord32 w (byteOffset (SignHtSeedChoice.loc j.val)/4))
    have okay (d:Fin 22):heldMem (alignToDword (SignHtSeedChoice.loc d.val)) ∧
        (alignToDword (SignHtSeedChoice.loc d.val)).toNat<0xffe178:=by
      unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;clear * - d;revert d;decide +kernel
    exact M _ (okay (SignHtEnds.asDigit j)).1 (okay (SignHtEnds.asDigit j)).2
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.count
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.type
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.len
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.stop
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.padAddr
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.size
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.padded
  · exact (M _ (by unfold heldMem SignHtLeafRound.protectedMem SignHtLeafStart.area;decide) (by decide)).trans cfg.leaves
theorem distinct {i j:Fin 1024} (lt:i.val<j.val) (a b:Fin 3):outputAt i a≠outputAt j b:=by
  intro eq;have q:=congrArg BitVec.toNat eq;rw [outNat,outNat] at q;have:=a.isLt;have:=b.isLt;omega

theorem rootSafe (i:Fin 1024) (q:Fin 3):SignHtLeafRound.protectedMem (outputAt i q):=by
  unfold SignHtLeafRound.protectedMem SignHtLeafStart.area;rw [outNat];have hi:=i.isLt;have hq:=q.isLt
  have ne(a:Word) (ha:a.toNat<0xff7c98):outputAt i q≠a:=by intro eq;have z:=congrArg BitVec.toNat eq;rw [outNat] at z;omega
  exact ⟨Or.inl (by dsimp [src];omega),Or.inl (by dsimp [dst];omega),Or.inr (by omega),ne _ (by decide),ne _ (by decide)⟩
end ShrincsGolfCandidate.Sparse2928.SignHtLeaves
#print axioms ShrincsGolfCandidate.Sparse2928.SignHtLeaves.config
