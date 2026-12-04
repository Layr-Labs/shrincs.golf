import ShrincsGolfCandidate.Sparse2928.Proof.SparseVerifyDecodePickCore
namespace ShrincsGolfCandidate.Sparse2928.VerifyDecodePick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsGolfCandidate.V3
open Rv RvCommon VerifyDecodePickBlocks VerifyDecodeDivWord
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

theorem scan (ways : Nat→Nat) (base sum n digit rank : Nat) (s : MachineState) (pc : s.pc=0x13d8)
    (u : Cursor s base sum (n+1) digit rank) (tab : Table s base sum ways)
    (room : digit+n+1≤sum) (hs : sum≤16) (hr : rank<2^31) :
    let picked := RankedWords.scan ways sum (n+1) digit rank
    ∃ k t, Steps Images.verifyImage s k k t ∧ k≤8*(n+1) ∧ t.pc=0x1388 ∧
      t.getReg .x9=W picked.2 ∧ t.getReg .x21=W picked.1 ∧ Frame s t := by
  induction n generalizing s digit rank with
  | zero =>
    intro picked
    obtain ⟨tr,p⟩:=trial s base sum 1 digit rank ways pc u tab (by omega) hr
    by_cases less : rank<ways (sum-digit)
    · rw [if_pos less] at p
      have out : picked=(digit,rank) := by simp [picked,RankedWords.scan,less]
      rw [out]
      exact ⟨2,tested s,tr,by decide,p,(testedX9 s).trans u.x9,(testedX21 s).trans u.x21,tested_frame s⟩
    · rw [if_neg less] at p
      have nx:=advance base sum 0 digit rank s ways u tab room hr (by omega)
      have z := next_zero s u.x22
      have endStep:=done_steps _ z
      have out : picked=(digit+1,rank-ways (sum-digit)) := by simp [picked,RankedWords.scan,less]
      rw [out]
      exact ⟨8,done.res.toState (next s),(next_steps tr p).trans endStep,by decide,donePC _,(doneX9 _).trans nx.x9,(doneX21 _).trans nx.x21,(next_frame s).trans (done_frame _)⟩
  | succ n ih =>
    intro picked
    obtain ⟨tr,p⟩:=trial s base sum (n+2) digit rank ways pc u tab (by omega) hr
    by_cases less : rank<ways (sum-digit)
    · rw [if_pos less] at p
      have out : picked=(digit,rank) := by simp [picked,RankedWords.scan,less]
      rw [out]
      exact ⟨2,tested s,tr,by omega,p,(testedX9 s).trans u.x9,(testedX21 s).trans u.x21,tested_frame s⟩
    · rw [if_neg less] at p
      have nx:=advance base sum (n+1) digit rank s ways u tab room hr (by omega)
      have again := next_pos s n (by omega) u.x22
      obtain ⟨k,t,tail,hk,pe,x9,x21,fr⟩:=ih (digit+1) (rank-ways (sum-digit)) (next s)
        again nx (table_mem tab (next_frame s).2) (by omega) (by omega)
      have out : picked=RankedWords.scan ways sum (n+1) (digit+1) (rank-ways (sum-digit)) := by
        simp [picked,RankedWords.scan,less]
      rw [out]
      exact ⟨7+k,t,(next_steps tr p).trans tail,by omega,pe,x9,x21,(next_frame s).trans fr⟩
end ShrincsGolfCandidate.Sparse2928.VerifyDecodePick

#print axioms ShrincsGolfCandidate.Sparse2928.VerifyDecodePick.scan
