import ShrincsGolf.Riscv

/-! Addresses of the joint digest-carry state and the top-tree cache. -/
namespace ShrincsGolfCandidate.Bgs4.Machine.SignAddresses

open ShrincsGolf.Riscv

def ADDR_POS : Word := 0x1388#64
def ADDR_TC0 : Word := 0x1390#64
def ADDR_TC1 : Word := 0x1398#64
def ADDR_L3_CACHE : Word := 0x80000#64

end ShrincsGolfCandidate.Bgs4.Machine.SignAddresses
