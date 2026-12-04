import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyUpperRound
namespace ShrincsGolfCandidate.Sparse2928.VerifyUpperRound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 V3 Rv RvCommon Requests
open _root_.Sparse2928.Digits VerifyUpperBlocks
set_option maxHeartbeats 750000
set_option maxRecDepth 12000

abbrev Outside (a:Word) : Prop :=
  (a.toNat<0xffe5f8 ∨ 0xffe808≤a.toNat) ∧ (a.toNat<dst ∨ 0xffe898≤a.toNat)

theorem Result.outside {s t:MachineState} {j:Fin 22} {len:Nat} {x:Node129} (r:Result s t j len x)
    (a:Word) (outside:Outside a) : t.getMem a=s.getMem a := by
  have b : ∀ j:Fin 22, 0xffe5f8≤(VerifyUpperStore.slot j.val).toNat ∧ (VerifyUpperStore.slot j.val).toNat<0xffe808 ∧
    0xffe5f8≤(VerifyUpperStore.slot j.val+8).toNat ∧ (VerifyUpperStore.slot j.val+8).toNat<0xffe808 ∧
    0xffe5f8≤(VerifyUpperStore.slot j.val+16).toNat ∧ (VerifyUpperStore.slot j.val+16).toNat<0xffe808 := by decide +kernel
  obtain ⟨h0,h1,h2,h3,h4,h5⟩:=b j
  obtain ⟨ar,ac⟩:=outside
  exact r.frame a ac (fun eq=>by subst a;omega) (fun eq=>by subst a;omega) (fun eq=>by subst a;omega)

theorem Result.other {s t:MachineState} {j k:Fin 22} {len:Nat} {x y:Node129} (r:Result s t j len x)
    (unequal:k≠j) (v:endpoint s k.val y) : endpoint t k.val y := by
  have pins : ∀ (k j:Fin 22), k≠j → ∀ q:Fin 3,
     let a:=VerifyUpperStore.slot k.val+VerifyWotsDigitStep.W (8*q.val)
     (a.toNat<dst ∨ 0xffe898≤a.toNat) ∧ a≠VerifyUpperStore.slot j.val ∧ a≠VerifyUpperStore.slot j.val+8 ∧
       a≠VerifyUpperStore.slot j.val+16 := by decide +kernel
  have m (q:Fin 3) : let a:=VerifyUpperStore.slot k.val+VerifyWotsDigitStep.W (8*q.val);t.getMem a=s.getMem a := by
    obtain ⟨a,b,c,d⟩:=pins k j unequal q
    exact r.frame _ a b c d
  have m0:t.getMem (VerifyUpperStore.slot k.val)=s.getMem (VerifyUpperStore.slot k.val) := by simpa [VerifyWotsDigitStep.W] using m 0
  exact ⟨m0.trans v.1,(m 1).trans v.2.1,(m 2).trans v.2.2⟩

structure Inputs (s:MachineState) (p:Wire.Decoded) (l:Fin 4) (leaf:Nat) (tree lo hi:Word) : Prop where
  regs : Control s l leaf tree
  digits : ∀ j:Fin (htL l),VerifyDecodeReadback.read32 s.mem (VerifyWotsBodies.slot j.val)=
    (VerifyWotsDigitStep.W (extractDigit l lo hi j)).truncate 32
  nodes : ∀ j:Fin (htL l),let a:=VerifyWirePayload.slot (nix j); let x:=p.nodes (nix j)
    s.getMem a=x.1 ∧ s.getMem (a+8)=x.2.1 ∧ s.getMem (a+16)=topBit64 x.2.2

theorem Result.inputs {s t:MachineState} {p:Wire.Decoded} {l:Fin 4} {leaf:Nat} {tree lo hi:Word}
    {j:Fin 22} {len:Nat} {x:Node129} (r:Result s t j len x) (i:Inputs s p l leaf tree lo hi) :
    Inputs t p l leaf tree lo hi := by
  obtain ⟨c,di,no⟩:=i
  obtain ⟨spc,stride,address,cap,zeros,head,node,dig,lenr,ends⟩:=c
  constructor
  · constructor <;> first | (apply Eq.trans (r.regs _ (by decide));assumption)
  · intro k
    change extractWord32 (t.getMem (alignToDword (VerifyWotsBodies.slot k.val))) _=_
    have b:Outside (alignToDword (VerifyWotsBodies.slot k.val)) :=
      (by decide +kernel : ∀ l:Fin 4,∀ k:Fin (htL l),Outside (alignToDword (VerifyWotsBodies.slot k.val))) l k
    rw [r.outside _ b];exact di k
  · intro k
    let a:=VerifyWirePayload.slot (nix k)
    have b:Outside a ∧ Outside (a+8) ∧ Outside (a+16) :=
      (by decide +kernel : ∀ l:Fin 4,∀ k:Fin (htL l),let a:=VerifyWirePayload.slot (nix k)
                          Outside a ∧ Outside (a+8) ∧ Outside (a+16)) l k
    obtain ⟨h0,h8,h16⟩:=no k
    exact ⟨(r.outside _ b.1).trans h0,(r.outside _ b.2.1).trans h8,(r.outside _ b.2.2).trans h16⟩

end ShrincsGolfCandidate.Sparse2928.VerifyUpperRound
#print axioms ShrincsGolfCandidate.Sparse2928.VerifyUpperRound.Result.inputs
