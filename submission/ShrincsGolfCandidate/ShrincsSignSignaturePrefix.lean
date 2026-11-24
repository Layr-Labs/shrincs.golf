import ShrincsGolfCandidate.ShrincsSignOutputEncoding
import ShrincsGolfCandidate.ShrincsSignChainResult
/-! Extending an initialized signature in memory preserves all earlier encoded fields. -/
namespace ShrincsGolfCandidate.ShrincsSignSignaturePrefix
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsForsAuthRoot (inputNode)
open ShrincsSignatureMemory (forsTree xmss)
open ShrincsSignChainResult (seed)
set_option maxRecDepth 32768
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

structure Prefix (sig : ShrincsSha2.Signature) (count : Nat) (s : MachineState) : Prop where
  randomness : ShrincsBytes.unpack (inputNode s 224 0) = sig.randomness
  fors : ∀ j : Fin 10, forsTree s j = sig.fors[j.val]'j.isLt
  layers : ∀ j : Fin 5, j.val < count → xmss s j = sig.hypertree[j.val]'j.isLt

theorem seed_mem (s t : MachineState) (h : ∀ addr : Word, addr.toNat < 240 → t.getMem addr = s.getMem addr) : seed t = seed s :=
  congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v) (congrArg₂ (fun hi lo : Word => hi ++ lo) (h 136#64 (by decide)) (h 128#64 (by decide)))

theorem node_mem (s t : MachineState) (bound base i : Nat) (hb : bound ≤ 6000)
    (h : ∀ addr : Word, addr.toNat < bound → t.getMem addr = s.getMem addr) (hn : base+16*i+8 < bound) :
    inputNode t base i = inputNode s base i := by
  have word (n : Nat) (hnb : n < bound) : t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) :=
    h _ ((Nat.mod_eq_of_lt (by omega : n < 2^64)).trans_lt hnb)
  exact congrArg₂ (fun hi lo : Word => hi ++ lo) (word _ hn) (word _ (by omega))

private theorem pack_fors (a b : SLHDSA.ForsTreeSigCore ShrincsSha2.params ShrincsSha2.primitives.core)
    (hs : a.sk = b.sk) (ha : a.auth = b.auth) : a = b := by
  cases a; cases b; cases hs; cases ha; rfl

private theorem pack_xmss (a b : SLHDSA.XmssSig ShrincsSha2.params ShrincsSha2.primitives.core)
    (hw : a.wots = b.wots) (ha : a.auth = b.auth) : a = b := by
  cases a; cases b; cases hw; cases ha; rfl

theorem fors_mem (s t : MachineState) (h : ∀ addr : Word, addr.toNat < 2480 → t.getMem addr = s.getMem addr) (j : Fin 10) :
    forsTree t j = forsTree s j := by
  have hj := j.isLt
  apply pack_fors
  · exact congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v) (node_mem s t 2480 (240+224*j.val) 0 (by decide) h (by omega))
  · apply Vector.ext
    intro k hk
    change k < 13 at hk
    simp only [forsTree,Vector.getElem_ofFn]
    exact congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v) (node_mem s t 2480 (256+224*j.val) k (by decide) h (by omega))

theorem xmss_mem (s t : MachineState) (j : Fin 5)
    (h : ∀ addr : Word, addr.toNat < 3184+704*j.val → t.getMem addr = s.getMem addr) : xmss t j = xmss s j := by
  have hj := j.isLt
  apply pack_xmss
  · apply Vector.ext
    intro k hk
    change k < 35 at hk
    simp only [xmss,Vector.getElem_ofFn]
    exact congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v) (node_mem s t (3184+704*j.val) (2480+704*j.val) k (by omega) h (by omega))
  · apply Vector.ext
    intro k hk
    change k < 9 at hk
    simp only [xmss,Vector.getElem_ofFn]
    exact congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v) (node_mem s t (3184+704*j.val) (3040+704*j.val) k (by omega) h (by omega))

theorem transfer (sig : ShrincsSha2.Signature) (n : Nat) (s t : MachineState) (hs : Prefix sig n s)
    (h : ∀ addr : Word, addr.toNat < 2480+704*n → t.getMem addr = s.getMem addr) : Prefix sig n t := by
  have low (addr : Word) (ha : addr.toNat < 2480) := h addr (by omega)
  refine ⟨(congrArg (fun v : Bytes 16 => ShrincsBytes.unpack v) (node_mem s t 2480 224 0 (by decide) low (by decide))).trans hs.randomness,
    fun j => (fors_mem s t low j).trans (hs.fors j),?_⟩
  intro j hj
  exact (xmss_mem s t j (fun addr ha => h addr (by omega))).trans (hs.layers j hj)

theorem add (sig : ShrincsSha2.Signature) (l : Fin 5) (s : MachineState) (prev : Prefix sig l.val s)
    (thisLayer : xmss s l = sig.hypertree[l.val]'l.isLt) : Prefix sig (l.val+1) s := by
  refine ⟨prev.randomness,prev.fors,?_⟩
  intro j hj
  by_cases h : j.val < l.val
  · exact prev.layers j h
  · have eq : j = l := Fin.ext (by omega)
    subst j; exact thisLayer

theorem bytes (sig : ShrincsSha2.Signature) (s : MachineState) (h : Prefix sig 5 s) : readBuffer s 224 5776 = ShrincsCompact.signatureWire sig :=
  ShrincsSignOutputEncoding.output s sig h.randomness h.fors (fun l => h.layers l l.isLt)
end ShrincsGolfCandidate.ShrincsSignSignaturePrefix
#print axioms ShrincsGolfCandidate.ShrincsSignSignaturePrefix.transfer
#print axioms ShrincsGolfCandidate.ShrincsSignSignaturePrefix.bytes
