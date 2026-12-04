import ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtualCollision
import ShrincsGolfCandidate.BigRung.Sec.AssemblyTerminalDisclosures
import ShrincsGolfCandidate.BigRung.Sec.LabelsClosure

namespace ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

open ShrincsGolf OracleComp OracleSpec Spec Sites BlindRates Extract Extract.SpecBridge LabelsProofs
open AssemblyGame AssemblyTerminal BlindSystem BlindDisclosure

set_option backward.isDefEq.respectTransparency false
set_option linter.constructorNameAsVariable false

theorem noHiddenGuess (a : Adversary sizes) (Q : ℕ) (t : List TapeDigest.Row) (g : Table sites.Site)
    (w : CutOut × St7) (hw : w ∈ support ((simulateQ (H7 g) (MGL a Q)).run (st0 t)))
    (hwide : w.2.2.advance = false) (sk : SecretKey) (base : Hash) (he : AssemblyReplay.Explains g sk w base)
    (rows : ProbeRows w) (term : BlindSitesLazy.Terminal sites g w.2.1.1.2.1)
    (b : Bool) (rq : List Message) (hr : w.1.1 = some (b, rq)) :
    let hash := BlindSitesSound.overlay sites g base
    ∀ q ∈ w.1.2.filterMap probeOf, ¬ QEvent ((FS hash sk).HiddenGuess (returnedOf hash (histOf hash sk rq))) q := by
  let hash := BlindSitesSound.overlay sites g base
  let hist := histOf hash sk rq
  let ds := hist.filterMap fun e => Labels.discPure hash sk e.1
  change ∀ q ∈ w.1.2.filterMap probeOf, ¬ QEvent ((FS hash sk).HiddenGuess (returnedOf hash hist)) q
  have hhist (entry : Message × Bytes frozen.S) (hm : entry ∈ hist) :
      Spec.eval hash (Spec.sign frozen sk entry.1) = some entry.2 := by
    obtain ⟨msg, _, hx⟩ := List.mem_filterMap.mp hm
    obtain ⟨sig, hs, rfl⟩ := Option.map_eq_some_iff.mp hx
    exact hs
  have codes : ∀ d ∈ ds, ∀ tree, Cover.IsCodeword child (d.word tree) := by
    intro d hd tree
    obtain ⟨entry, hm, hd⟩ := List.mem_filterMap.mp hd
    obtain ⟨_, dd, sel, _, hp, _, htrack⟩ := Labels.tracks_return hash sk _ _ (hhist entry hm)
    obtain rfl := Option.some.inj (hp.symm.trans hd)
    rw [(htrack.tree tree).2]; exact (sel.word tree).property
  obtain ⟨oclosure, fclosure⟩ := Labels.discClosure hash sk hist hhist
  have forest (idx gc : ℕ) (hi : idx < 2 ^ 39) (hg : gc < 512) :
      fsignedOf ds (BitVec.ofNat 40 idx) (BitVec.ofNat 12 gc) = (FS hash sk).fsigned (returnedOf hash hist) idx gc := by
    ext u; simpa only [index40 hi, child12 hg] using fclosure (BitVec.ofNat 40 idx) (BitVec.ofNat 12 gc) u
  have pub {call site honest} (link : StepFrame hash sk call site honest)
      (hq : frame frozen call ∈ w.1.2.filterMap probeOf) (hh : honest) (parent : Site)
      (hp : parent ∈ site.parents) (hw' : parent.width = .w129) :
      Pub sites (BlindSitesSound.disclosed slots ds) parent := by
    apply Pub.mono (disclosureSubset a Q t g w hw hwide sk base he b rq hr)
    exact term.no_hidden_guess (loggedSite rows hq link.addr) link.addr
      ((link.wire.mpr hh).trans (congrArg (sites.wire site) he.table.symm)) parent hp hw'
  rintro _ hq ⟨call, range, rfl, guess⟩
  cases call <;> try exact guess
  case fstep idx gc group chain pos value =>
    obtain ⟨_, hi, hg, hp⟩ := frame_fstep range
    let p : Fin (child.w - 1) := ⟨pos, by omega⟩
    have known := pub (fstepFrame hash sk idx gc group chain p value range) hq guess.1 _
      (List.mem_singleton_self _) (Site.width_fslot ..)
    have ex := (pub_fslot_exposed codes).mp known
    rw [forest idx gc hi hg] at ex
    exact guess.2 ex
  case fgstep idx gc group pos value =>
    obtain ⟨_, hi, hg, hp⟩ := frame_fgstep range
    let p : Fin (child.w2 - 1) := ⟨pos, by omega⟩
    have known := pub (fgstepFrame hash sk idx gc group p value range) hq guess.1 _
      (List.mem_singleton_self _) (Site.width_gslot ..)
    have ex := (pub_gslot_exposed codes).mp known
    rw [forest idx gc hi hg] at ex
    exact guess.2 ex
  case ostep layerId key chain pos value =>
    obtain ⟨hi, _, hk, hc, hp⟩ := frame_ostep range
    let i : Fin LAYERS := ⟨layerId, hi⟩
    let c : Fin (layer i).chains := ⟨chain.val, hc⟩
    change pos + 1 < (layer i).radix at hp
    let p : Fin ((layer i).radix - 1) := ⟨pos, by omega⟩
    have known := pub (ostepFrame hash sk i key c p value range) hq guess.1 _
      (List.mem_singleton_self _) (Site.width_oslot ..)
    obtain ⟨x, hx, hpos⟩ := pub_oslot_exposed.mp known
    obtain ⟨y, hy, hxy⟩ := (oclosure i (BitVec.ofNat 40 key) x).mp hx
    apply guess.2
    refine ⟨y, ?_, ?_⟩
    · simpa only [index40 hk] using hy
    · change (frozen.layer i.val).radix chain.val - 1 ≤ pos + y chain
      rw [frozen_radix i chain.val hc, ← hxy c chain rfl]
      exact hpos

end ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual

#print axioms ShrincsGolfCandidate.BigRung.Sec.AssemblyVirtual.noHiddenGuess
