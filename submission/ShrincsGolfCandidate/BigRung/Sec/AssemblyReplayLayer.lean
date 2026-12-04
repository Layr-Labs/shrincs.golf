import ShrincsGolfCandidate.BigRung.Sec.AssemblyStatements
import ShrincsGolfCandidate.BigRung.Sec.AssemblyReplayDigest

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyReplay

open ShrincsGolf OracleComp OracleSpec
open AssemblyStatements LayerDigest TapeSearch

set_option backward.isDefEq.respectTransparency false

private def LayerGood (ansP : Query → BitVec 256) (ansR : LKey → Transcript) (d : LState) : Prop :=
  Agrees ansP d.table ∧ Agrees ansR d.done

private theorem ensureBack {n : ℕ} {key : LKey} {d : LState} {w : Transcript × LState}
    (ansP : Query → BitVec 256) (ansR : LKey → Transcript) (hw : w ∈ support (ensure n key d))
    (hgood : LayerGood ansP ansR w.2) : LayerGood ansP ansR d ∧ ansR key = w.1 := by
  obtain ⟨htable, hdone⟩ := hgood
  exact ⟨⟨fun q y old => htable q y (ensure_table_mono w hw q y old),
    fun k tr old => hdone k tr (ensure_done_mono w hw k tr old)⟩,
    hdone key w.1 (ensure_spec w hw).1⟩

private theorem answerBack {q : Query} {search : Option (LKey × Transcript)} {d : LState}
    {w : BitVec 256 × LState} (ansP : Query → BitVec 256) (ansR : LKey → Transcript)
    (hw : w ∈ support (answer q search d)) (hgood : LayerGood ansP ansR w.2) :
    LayerGood ansP ansR d ∧ ansP q = w.1 := by
  obtain ⟨htable, hdone⟩ := hgood
  rcases answer_support hw with ⟨hit, hstate⟩ | ⟨miss, hstate⟩
  · rw [hstate] at htable hdone
    exact ⟨⟨htable, hdone⟩, htable q w.1 hit⟩
  · rw [hstate] at htable hdone
    obtain ⟨hold, hy⟩ := agreesBeforeInsert ansP d.table q w.1 miss htable
    exact ⟨⟨hold, hdone⟩, hy⟩

private theorem layerBack {ι : Type} {Base : OracleSpec ι} (n : ℕ) (ansP : Query → BitVec 256)
    (ansR : LKey → Transcript) (op : LOp) (d : LState) (w : LayerSpec.Range op × LState)
    (hw : w ∈ support ((layer n op).run d)) (hgood : LayerGood ansP ansR w.2) :
    LayerGood ansP ansR d ∧ substL (Base := Base) ansP ansR (.inr op) = pure w.1 := by
  cases op with
  | request key =>
    obtain ⟨hstart, hy⟩ := ensureBack ansP ansR hw hgood
    exact ⟨hstart, congrArg (pure (f := OracleComp Base)) hy⟩
  | probe q val =>
    rw [layer_probe, probeStep] at hw
    cases ht : target q val with
    | none =>
      rw [ht] at hw
      obtain ⟨hstart, hy⟩ := answerBack ansP ansR hw hgood
      exact ⟨hstart, congrArg (pure (f := OracleComp Base)) hy⟩
    | some key =>
      rw [ht, mem_support_bind_iff] at hw
      obtain ⟨mid, hsearch, hanswer⟩ := hw
      obtain ⟨hmid, hy⟩ := answerBack ansP ansR hanswer hgood
      exact ⟨(ensureBack ansP ansR hsearch hmid).1, congrArg (pure (f := OracleComp Base)) hy⟩

theorem layerReplay : AssemblyStatements.LayerReplay := by
  intro ι Base S n hb α p s z hz ansP ansR htable hdone
  exact (parallelReplay hb (layer n) (substL ansP ansR) (LayerGood ansP ansR) (fun _ => rfl)
    (layerBack n ansP ansR) p s LState.init z hz ⟨htable, hdone⟩).2

end ShrincsGolfCandidate.BigRung.Sec.AssemblyReplay

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyReplay.layerReplay
