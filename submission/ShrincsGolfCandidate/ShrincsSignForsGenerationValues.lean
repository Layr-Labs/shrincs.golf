import ShrincsGolfCandidate.ShrincsSignForsGenerationContext
import ShrincsGolfCandidate.ShrincsSignForsDecodeEntry
import ShrincsGolfCandidate.ShrincsSignForsIterationSlots
import ShrincsGolfCandidate.ShrincsSignForsSiblingPathValues
import ShrincsGolfCandidate.ShrincsSignForsGeneration
/-! All ten trees written by the compiled FORS signing loop form the reference signature. -/
namespace ShrincsGolfCandidate.ShrincsSignForsGenerationValues
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsSignForsSigningIteration (result hashed)
open ShrincsSignForsGenerationContext (IndexTable before_store after_store outer_registers next_selected)
open ShrincsSignForsIterationSlots (messageDigest signature_secret auth_after_secret prior_tree iteration_seed)
open ShrincsSignForsTreeIndices (baseAddress)
open ShrincsSignChainResult (seed)
open ShrincsSignatureMemory (forsTree)
open ShrincsForsLoaded (treeBits leafBits)
open ShrincsForsDecodedIndices (globalBits)
open ShrincsSignForsSiblingArguments (siblingIndex)
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

structure Registers (a : BitVec 256) (j : Fin 10) (s : MachineState) : Prop where
  tree : s.getReg .x8 = (treeBits a).setWidth 64
  leaf : s.getReg .x9 = (leafBits a).setWidth 64
  index : s.getReg .x27 = (globalBits a j).setWidth 64
  treeArg : s.getReg .x10 = (treeBits a).setWidth 64
  leafArg : s.getReg .x11 = (leafBits a).setWidth 64
  siblingArg : s.getReg .x13 = BitVec.ofNat 64 (siblingIndex (globalBits a j).toNat 0)

def reference (hash : Hash) (a : BitVec 256) (sk : ShrincsSha2.Node) :
    SLHDSA.ForsSigCore ShrincsSha2.params ShrincsSha2.primitives.core :=
  let sig := SLHDSA.forsSign (ShrincsWotsSecurity.rawPrimitives hash) (messageDigest a) sk
    ShrincsMachine.publicSeed (baseAddress (treeBits a) (leafBits a))
  Vector.ofFn fun j : Fin 10 => ⟨(sig[j.val]'j.isLt).sk,(sig[j.val]'j.isLt).auth⟩

private theorem index_context (a : BitVec 256) (j : Fin 10) (s : MachineState) (hs : Registers a j s) :
    let idx := ShrincsSignForsSiblingReference.globalIndex (messageDigest a) j
    ShrincsSignForsSiblingPathValues.Context (treeBits a) (leafBits a) idx s ∧
    ShrincsSignForsSiblingPathValues.Arguments (treeBits a) (leafBits a) idx 0 s := by
  dsimp only
  have hg : ShrincsSignForsSiblingReference.globalIndex (messageDigest a) j = (globalBits a j).toNat :=
    (ShrincsForsDecodedIndices.global_spec a j).symm
  rw [hg]
  exact ⟨⟨hs.tree,hs.leaf,by rw [BitVec.ofNat_toNat]; exact hs.index⟩,⟨hs.treeArg,hs.leafArg,hs.siblingArg⟩⟩

private theorem pack_tree (t : SLHDSA.ForsTreeSigCore ShrincsSha2.params ShrincsSha2.primitives.core)
    (secret : ShrincsSha2.Node) (auth : Vector ShrincsSha2.Node 13) (hs : t.sk = secret) (ha : t.auth = auth) :
    t = ⟨secret,auth⟩ := by cases t; cases hs; cases ha; rfl

private theorem auth_after_path (hash : Hash) (j : Fin 10) (s : MachineState) :
    (forsTree (result hash j s) j).auth = (forsTree (ShrincsSignForsSiblingLoop.run hash j 13 0 s) j).auth := by
  exact (auth_after_secret hash j s).trans (congrArg (fun x => (forsTree x j).auth)
    (show ShrincsSignForsSigningIteration.path hash j s = ShrincsSignForsSiblingLoop.run hash j 13 0 s from rfl))

private theorem one_auth (hash : Hash) (a : BitVec 256) (j : Fin 10) (s : MachineState) (hs : Registers a j s) :
    (forsTree (result hash j s) j).auth =
      ((SLHDSA.forsSign (ShrincsWotsSecurity.rawPrimitives hash) (messageDigest a) (seed s)
        ShrincsMachine.publicSeed (baseAddress (treeBits a) (leafBits a)))[j.val]'j.isLt).auth := by
  have inputs := index_context a j s hs
  exact (auth_after_path hash j s).trans (ShrincsSignForsSiblingPathValues.signature_auth hash j
    (treeBits a) (leafBits a) (messageDigest a) s inputs.1 inputs.2)

private theorem reference_get (hash : Hash) (a : BitVec 256) (sk : ShrincsSha2.Node) (j : Fin 10) :
    let item := (SLHDSA.forsSign (ShrincsWotsSecurity.rawPrimitives hash) (messageDigest a) sk
      ShrincsMachine.publicSeed (baseAddress (treeBits a) (leafBits a)))[j.val]'j.isLt
    (reference hash a sk)[j.val]'j.isLt = ⟨item.sk,item.auth⟩ := by
  unfold reference
  rw [Vector.getElem_ofFn]

theorem one (hash : Hash) (a : BitVec 256) (j : Fin 10) (s : MachineState) (hs : Registers a j s) :
    forsTree (result hash j s) j = (reference hash a (seed s))[j.val]'j.isLt :=
  (pack_tree (forsTree (result hash j s) j) _ _
    (signature_secret hash j s (treeBits a) (leafBits a) a hs.tree hs.leaf hs.index)
    (one_auth hash a j s hs)).trans (reference_get hash a (seed s) j).symm

theorem next_registers (hash : Hash) (a : BitVec 256) (j : Fin 9) (s : MachineState)
    (hr : Registers a ⟨j.val,by omega⟩ s) (ht : IndexTable a s) :
    Registers a ⟨j.val+1,by omega⟩ (result hash ⟨j.val,by omega⟩ s) := by
  have ho := outer_registers hash j s
  have h8 := ho.1.trans hr.tree
  have h9 := ho.2.trans hr.leaf
  have ha := ShrincsSignForsDecodeEntry.following_arguments a (hashed hash ⟨j.val,by omega⟩ s) j
    (before_store hash _ s a ht _)
  exact ⟨h8,h9,next_selected hash j s a ht,ha.1.trans h8,ha.2.1.trans h9,ha.2.2⟩

def Prefix (hash : Hash) (a : BitVec 256) (sk : ShrincsSha2.Node) (i : Nat) (s : MachineState) : Prop :=
  ∀ k : Fin 10, k.val < i → forsTree s k = (reference hash a sk)[k.val]'k.isLt

theorem loop (hash : Hash) (a : BitVec 256) (sk : ShrincsSha2.Node) (n i : Nat) (hb : i+n ≤ 10)
    (s : MachineState) (hsk : seed s = sk) (ht : IndexTable a s)
    (hr : ∀ hi : i < 10, Registers a ⟨i,hi⟩ s) (hp : Prefix hash a sk i s) :
    Prefix hash a sk (i+n) (ShrincsSignForsSigningLoop.run hash n i s) := by
  induction n generalizing i s with
  | zero => simpa only [ShrincsSignForsSigningLoop.run, Nat.add_zero] using hp
  | succ n ih =>
    have hi : i < 10 := by omega
    let j : Fin 10 := ⟨i,hi⟩
    let t := result hash j s
    have hp' : Prefix hash a sk (i+1) t := by
      intro k hk
      by_cases h : k.val < i
      · exact (prior_tree hash j k h s).trans (hp k h)
      · have he : k = j := Fin.ext (show k.val = i by omega)
        subst k
        have hv := one hash a j s (hr hi)
        rwa [hsk] at hv
    have hn : ∀ h : i+1 < 10, Registers a ⟨i+1,h⟩ t :=
      fun h => next_registers hash a ⟨i,by omega⟩ s (hr hi) ht
    have done := ih (i+1) (by omega) t ((iteration_seed hash j s).trans hsk)
      (after_store hash j s a ht) hn hp'
    rw [ShrincsSignForsSigningLoop.run, dif_pos hi]
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using done

theorem signature (hash : Hash) (s : MachineState) :
    (Vector.ofFn fun j : Fin 10 => forsTree (ShrincsSignForsGeneration.result hash s) j) =
      reference hash (ShrincsSignForsDecodeEntry.digestAnswer hash s) (seed (ShrincsSignForsEntry.result hash s)) := by
  let a := ShrincsSignForsDecodeEntry.digestAnswer hash s
  let t := ShrincsSignForsEntry.result hash s
  have hpos := ShrincsSignForsDecodeEntry.positions hash s
  have hargs := ShrincsSignForsDecodeEntry.arguments hash s
  have hr : Registers a 0 t := ⟨hpos.1,hpos.2,ShrincsSignForsDecodeEntry.selected hash s,
    hargs.1,hargs.2.1,hargs.2.2⟩
  have h := loop hash a (seed t) 10 0 (by decide) t rfl (ShrincsSignForsDecodeEntry.table hash s)
    (fun _ => hr) (fun _ h => (Nat.not_lt_zero _ h).elim)
  apply Vector.ext
  intro k hk
  rw [Vector.getElem_ofFn]
  exact h ⟨k,hk⟩ hk

end ShrincsGolfCandidate.ShrincsSignForsGenerationValues
#print axioms ShrincsGolfCandidate.ShrincsSignForsGenerationValues.signature
