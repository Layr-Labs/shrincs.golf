import ShrincsGolfCandidate.Wct5.GroupedFast
import ShrincsGolfCandidate.Wct5.Security.FiniteTable

namespace ShrincsGolfCandidate.Wct5.GroupedFast

open ShrincsGolf OracleComp OracleSpec
open ShrincsGolfCandidate.Wct5
open Wire Codebook Scheme GroupedWire GroupedScheme
open ShrincsGolfCandidate.Wct5.Security.FiniteTable

set_option maxRecDepth 10000
set_option maxHeartbeats 500000

abbrev Details := ParsedSig × Nat × (Nat → Nat)

/-- Public queries shared by the verifier and the internal forgery expander. -/
def scan (msg : Message) (pk : PublicKey) (s : Short) : OracleComp HashSpec (Option Details) := do
  match decodeSig (baseWire s) with
  | none => pure none
  | some p =>
    let found ← searchLoop (fun c => wireHMsg c p.r msg) decodeHMsg 4 p.ctrFts.toNat
    match found with
    | none => pure none
    | some (f,posBv,coords) =>
      let roots ← verifyWctLoop posBv.toNat coords p.nodes WCT_K []
      let fr ← hQuery (wireForestRoot posBv.toNat roots)
      return (← collectHt p.nodes p.ctrsHt D_LAYERS posBv.toNat (ansNode fr)).bind
        fun (top,cs) => if nodeLo top = pk then some (p,f,cs) else none

def finalize (s : Short) (d : Details) := finish s d.1 d.2.1 d.2.2

theorem expand_scan (msg : Message) (pk : PublicKey) (s : Short) :
    expand msg pk s = (fun r => r.bind (finalize s)) <$> scan msg pk s := by
  unfold expand scan
  cases decodeSig (baseWire s) with
  | none => simp
  | some p =>
    dsimp only; rw [map_bind]; congr 1; funext found
    rcases found with _ | ⟨f,pos,coords⟩
    · simp
    · dsimp only; rw [map_bind]; congr 1; funext roots
      rw [map_bind]; congr 1; funext fr
      rw [map_bind]; congr 1; funext ht
      rcases ht with _ | ⟨top,cs⟩
      · simp
      · by_cases ok : nodeLo top = pk <;> simp [ok,finalize]

theorem fast_scan (msg : Message) (pk : PublicKey) (s : Short) :
    verifyFast (msg,pk,s) = (fun r => r.map (fun _ => ())) <$> scan msg pk s := by
  unfold verifyFast scan
  dsimp only
  cases decodeSig (baseWire s) with
  | none => simp
  | some p =>
    dsimp only; rw [map_bind]; congr 1; funext found
    rcases found with _ | ⟨f,pos,coords⟩
    · simp
    · dsimp only; rw [map_bind]; congr 1; funext roots
      rw [map_bind]; congr 1; funext fr
      rw [← ht_project,bind_map_left,map_bind]
      congr 1; funext ht
      rcases ht with _ | ⟨top,cs⟩
      · simp
      · by_cases ok : nodeLo top = pk <;> simp [ok]

theorem calls_fast (h : Hash) (msg : Message) (pk : PublicKey) (s : Short) :
    calls h (verifyFast (msg,pk,s)) = calls h (expand msg pk s) := by
  rw [fast_scan,expand_scan]
  simp only [map_eq_bind_pure_comp,calls_bind,Function.comp_apply,calls_pure,Nat.add_zero]

theorem blocks_fast (h : Hash) (msg : Message) (pk : PublicKey) (s : Short) :
    compBlocks h (verifyFast (msg,pk,s)) = compBlocks h (expand msg pk s) := by
  rw [fast_scan,expand_scan]
  simp only [map_eq_bind_pure_comp,compBlocks_bind,Function.comp_apply,compBlocks_pure,Nat.add_zero]

end ShrincsGolfCandidate.Wct5.GroupedFast
