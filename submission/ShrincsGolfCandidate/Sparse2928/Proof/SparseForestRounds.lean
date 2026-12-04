import ShrincsGolfCandidate.Sparse2928.Proof.SparseRowReplay
namespace ShrincsGolfCandidate.Sparse2928.PublicSign
open ShrincsGolf OracleComp V3.Requests PublicVerify
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

def routeOwner (t : SampleTape.Fields) (s : Fin 11) := SampleTape.owner t.2.1 t.2.2.1 s

theorem owner_check {g : GuardShape} (h : Hash) (sk : SecretKey) (s : Fin 11) (r : OpenRow g)
    (count : Nat) (bound : r.owner.addr<count) (next : Option Table) :
    let res:=run h (owners sk s r count next)
    res.2.length=g.depth+1 ∧ ∀ given : Fin (g.depth+1)→Label,
      (∀ j,given j=res.2.getD j.val zero) →
      run h (row s r given (next.map (fun t=>t ((r.owner.addr%16)*16+r.edge.val))))=res.1 r.owner.addr := by
  simp only [run,owners,evalWithAnswerFn_bind,evalWithAnswerFn_pure,PublicKeygen.eval_gather,extend,dif_pos bound]
  exact row_replays h sk s r next

def middleVerify (t : SampleTape.Fields) (p : Wire.Decoded) (x : Label) (s : Fin 10) : M Label :=
  row s.castSucc (SampleTape.middleRow t s) (fun j=>p.nodes ⟨4+5*(9-s.val)+j.val,by have := j.isLt; change j.val<5 at this;omega⟩) (some x)

def atSlot (p : Wire.Decoded) (i : Nat) : Label := extend zero p.nodes i

/-- The folded middle tables preserve the signer's emitted wire order. The selected
child is recovered through its two-nibble owner address at each intermediate row. -/
theorem middle_rounds (h : Hash) (sk : SecretKey) (t : SampleTape.Fields)
    (n : Nat) (hn : n≤10) (acc : Table × List Label) :
    let rounds:=stages n hn
    let res:=run h (rounds.foldlM (forestMiddle sk t) acc)
    ∃ more : List Label, more.length=5*n ∧ res.2=acc.2++more ∧
      ∀ p : Wire.Decoded, (∀ k<more.length, atSlot p (4+5*(10-n)+k)=more.getD k zero) →
        run h (rounds.foldlM (middleVerify t p) (acc.1 (routeOwner t ⟨n,by omega⟩).addr)) =
          res.1 (routeOwner t 0).addr := by
  induction n generalizing acc with
  | zero => exact ⟨[],rfl,(List.append_nil _).symm,fun _ _=>rfl⟩
  | succ n ih =>
    let s : Fin 10 := ⟨n,by omega⟩
    let r:=SampleTape.middleRow t s
    let count:=if s.val=0 then 64 else 256
    let y:=run h (owners sk s.castSucc r count (some acc.1))
    let z : Table × List Label:=(y.1,acc.2++y.2)
    have bound : r.owner.addr<count := by
      by_cases i:s.val=0
      · have es : s=0 := Fin.ext i
        change (SampleTape.middleRow t s).owner.addr < (if s.val=0 then 64 else 256)
        rw [es];change t.2.1.1.val*16+t.2.1.2.val <64
        have := t.2.1.1.isLt; have := t.2.1.2.isLt;omega
      · change _ < (if s.val=0 then 64 else 256); rw [if_neg i];exact r.owner.addr_lt
    have owner:=owner_check h sk s.castSucc r count bound (some acc.1)
    change y.2.length=5 ∧ _ at owner
    have route : (r.owner.addr%16)*16+r.edge.val=(routeOwner t s.succ).addr :=
      (Owner.shift_addr r.owner r.edge).symm.trans (congrArg Owner.addr (SampleTape.owner_shift _ _ s).symm)
    have run_mid : run h (forestMiddle sk t acc s)=z := by
      simp only [run,forestMiddle,evalWithAnswerFn_bind,evalWithAnswerFn_pure];rfl
    obtain ⟨tail,len,layout,works⟩:=ih (by omega) z
    rw [stages_succ]
    simp only [List.foldlM_cons,run,evalWithAnswerFn_bind]
    refine ⟨y.2++tail,by rw [List.length_append,owner.1,len];omega,?_,?_⟩
    · change (run h ((stages n _).foldlM (forestMiddle sk t) (run h (forestMiddle sk t acc s)))).2=_
      rw [run_mid,layout];exact List.append_assoc _ _ _
    · intro p slots
      have inputs (j : Fin (middleShape.depth+1)) :
          p.nodes ⟨4+5*(9-s.val)+j.val,by have:=j.isLt;change j.val<5 at this;omega⟩ = y.2.getD j.val zero := by
        have small : j.val<5:=j.isLt
        have eq := slots j.val (by rw [List.length_append,owner.1];omega)
        rw [List.getD_append _ _ _ _ (by omega)] at eq
        have offset : 4+5*(10-(n+1))+j.val = 4+5*(9-s.val)+j.val := by dsimp [s];omega
        rw [offset] at eq
        exact (show atSlot p (4+5*(9-s.val)+j.val)=_ from dif_pos (by dsimp [s];omega)).symm.trans eq
      have layer := owner.2 _ inputs
      change run h (middleVerify t p (acc.1 ((r.owner.addr%16)*16+r.edge.val)) s)=y.1 r.owner.addr at layer
      rw [route] at layer
      have rest (k : Nat) (hk : k<tail.length) : atSlot p (4+5*(10-n)+k)=tail.getD k zero := by
        have eq:=slots (5+k) (by rw [List.length_append,owner.1];omega)
        rw [List.getD_append_right _ _ _ _ (by omega),owner.1,show 5+k-5=k by omega] at eq
        rwa [show 4+5*(10-(n+1))+(5+k)=4+5*(10-n)+k by omega] at eq
      change run h ((stages n _).foldlM (middleVerify t p) (run h (middleVerify t p (acc.1 (routeOwner t s.succ).addr) s))) =
        (run h ((stages n _).foldlM (forestMiddle sk t) (run h (forestMiddle sk t acc s)))).1 _
      rw [layer,run_mid]
      exact works p rest

end ShrincsGolfCandidate.Sparse2928.PublicSign
