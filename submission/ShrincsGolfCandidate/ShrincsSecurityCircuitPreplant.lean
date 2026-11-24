import ShrincsGolfCandidate.ShrincsSecurityPrivateRows
import ShrincsGolfCandidate.ShrincsSecurityOracleExt
/-! Full honest SHA2 label sampling inside the same countable split random oracle used by the adaptive candidate game. -/
namespace ShrincsGolfCandidate.ShrincsSecurityCircuitPreplant
open ShrincsGolf OracleComp OracleSpec
open ShrincsPrivateEncoding (Input)
open ShrincsSecurityPlantedTable (Cache Spec)
open ShrincsSecurityOracleEmbedding ShrincsSecurityOracleExt ShrincsSecurityHashSites ShrincsSecurityHashProgram
open ShrincsSecurityCircuitLabels (SecretRows Half)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 15000
set_option maxHeartbeats 1000000

abbrev Split := Model Input
abbrev RawCache := Cache Input

noncomputable def priv : SecretSite ↪ Input := ⟨fun u => .inr (.inl (ShrincsSecurityCircuitLabels.privateKey u)),
  fun _ _ he => ShrincsSecurityCircuitLabels.private_inj (Sum.inl.inj (Sum.inr.inj he))⟩

def sk (s : SecretRows) : Secrets := fun u => low (s u)
def pub (s : SecretRows) : domain (sk s) ↪ Input := ⟨fun q => .inl q.val,fun _ _ he => Subtype.ext (Sum.inl.inj he)⟩

noncomputable def privateCache (s : SecretRows) : RawCache := replace priv (fun u => some (s u)) ∅
noncomputable def planted (s : SecretRows) (r : Rows) : RawCache :=
  replace (pub s) (ShrincsSecurityCircuitSampling.paint (sk s) r order ∅) (privateCache s)

private theorem private_off (s : SecretRows) (q : Query) : privateCache s (.inl q) = none :=
  outside priv _ _ (by rintro ⟨_,e⟩; contradiction)

private theorem start (s : SecretRows) : replace (pub s) ∅ (privateCache s) = privateCache s := by
  funext v
  by_cases h : ∃ u, pub s u = v
  · obtain ⟨u,rfl⟩ := h; rw [at_index]; exact (private_off s u.val).symm
  · exact outside _ _ _ h

/-- The public cache hits exactly the canonical payload for each planted address. -/
theorem public_lookup (s : SecretRows) (r : Rows) (q : Query) : planted s r (.inl q) = ShrincsSecurityCircuitCache.lookup (sk s) r q := by
  classical
  by_cases hq : q ∈ domain (sk s)
  · let d : domain (sk s) := ⟨q,hq⟩
    change replace (pub s) _ _ (pub s d) = _
    rw [at_index]; unfold ShrincsSecurityCircuitCache.lookup ShrincsSecurityCircuitCache.decode
    rw [dif_pos hq]; rfl
  · rw [planted,outside (pub s) _ _ (by rintro ⟨u,e⟩; exact hq ((Sum.inl.inj e) ▸ u.property)),private_off]
    unfold ShrincsSecurityCircuitCache.lookup ShrincsSecurityCircuitCache.decode
    rw [dif_neg hq]; rfl

theorem private_lookup (s : SecretRows) (r : Rows) (u : SecretSite) : planted s r (priv u) = some (s u) := by
  rw [planted,outside (pub s) _ _ (by rintro ⟨d,e⟩; contradiction)]
  exact at_index priv _ _ u

noncomputable def secrets := into priv (ShrincsSecurityPrivateRows.read ShrincsSecurityPrivateRows.all (fun _ => 0))
noncomputable def circuit (s : SecretRows) := into (pub s) (visit (sk s) order (fun _ => 0))
noncomputable def prepare : OracleComp Split (SecretRows × Rows) := do
  let s ← secrets
  let r ← circuit s
  pure (s,r)

private theorem prepare_fixed (f : Input → BitVec 256) : ∃ t, simulateQ (ShrincsSecurityOracleExt.fixed f) prepare = pure t := by
  unfold prepare secrets circuit
  simp only [simulateQ_bind,into_fixed,pure_bind,simulateQ_pure]; exact ⟨_,rfl⟩

/-- The preparation is invisible to any continuation that uses the challenge's ordinary oracle operations. -/
theorem neutral {α : Type} (p : OracleComp Split α) :
    𝒮[(simulateQ (shared Input) p).run' ∅] = 𝒮[(simulateQ (shared Input) (prepare >>= fun _ => p)).run' ∅] := by
  apply ShrincsSecurityOracleExt.shared_ext
  intro f
  obtain ⟨t,ht⟩ := prepare_fixed f
  rw [simulateQ_bind,ht,pure_bind]

private theorem sample_secret {α : Type} (k : SecretRows × RawCache → ProbComp α) :
    𝒮[(simulateQ (shared Input) secrets).run ∅ >>= k] =
      𝒮[($ᵗ SecretRows) >>= fun s => k (s, privateCache s)] := by
  unfold secrets into
  rw [←replace_empty priv, raw_joint,bind_map_left]
  exact ShrincsSecurityPrivateRows.sampled _

private theorem sample_public {α : Type} (s : SecretRows) (k : Rows × RawCache → ProbComp α) :
    𝒮[(simulateQ (shared Input) (circuit s)).run (privateCache s) >>= k] =
      𝒮[($ᵗ Rows) >>= fun r => k (r,planted s r)] := by
  unfold circuit into
  conv_lhs => rw [←start s,raw_joint,bind_map_left]
  exact ShrincsSecurityCircuitSampling.sampled (sk s) _

/-- The actual joint distribution of all private and public labels and the warmed raw cache, for arbitrary postprocessing. -/
theorem prepared {α : Type} (k : (SecretRows × Rows) × RawCache → ProbComp α) :
    𝒮[(simulateQ (shared Input) prepare).run ∅ >>= k] =
      𝒮[($ᵗ SecretRows) >>= fun s => ($ᵗ Rows) >>= fun r => k ((s,r),planted s r)] := by
  simp only [prepare,simulateQ_bind,simulateQ_pure,StateT.run_bind,StateT.run_pure,bind_assoc,pure_bind]
  rw [sample_secret]
  apply evalSPMF_bind_congr' _; intro s
  exact sample_public s _

/-- Every adaptive shared-oracle experiment has the same joint output law when
started from the independently labeled private and public candidate circuit. -/
theorem presample {α : Type} (p : OracleComp Split α) :
    𝒮[(simulateQ (shared Input) p).run' ∅] =
      𝒮[($ᵗ SecretRows) >>= fun s => ($ᵗ Rows) >>= fun r => (simulateQ (shared Input) p).run' (planted s r)] := by
  rw [neutral p,simulateQ_bind,StateT.run'_eq,StateT.run_bind,map_bind]
  exact prepared (fun st => (simulateQ (shared Input) p).run' st.2)

end ShrincsGolfCandidate.ShrincsSecurityCircuitPreplant
#print axioms ShrincsGolfCandidate.ShrincsSecurityCircuitPreplant.presample
#print axioms ShrincsGolfCandidate.ShrincsSecurityCircuitPreplant.public_lookup
