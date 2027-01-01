import Oscillatory

/-! Swapping tapes in an arbitrary adaptive tree. -/
noncomputable section
namespace TapeSymmetry
open Oscillatory Tape

def exchangeTree : Tree → Tree
  | .leaf => .leaf
  | .first u v => .second (exchangeTree u) (exchangeTree v)
  | .second u v => .first (exchangeTree u) (exchangeTree v)

def exchange (N : ℕ) (x : Cell) : Cell := (N-x.1,x.2.2,x.2.1)

variable {N : ℕ}

theorem exchange_pay (x : Cell) (hx : x.1 ≤ N) (t : Tree) (k i l j : ℕ) :
    total (cellPay N (exchange N x)) (exchangeTree t) l j k i =
      total (cellPay N x) t k i l j := by
  induction t generalizing k i l j with
  | leaf =>
    rcases x with ⟨r,u,v⟩
    simp only [total,exchangeTree,cellPay,exchange,Prod.mk.injEq] at hx ⊢
    have he : (l+k=N ∧ l=N-r ∧ j=v ∧ i=u) ↔ (k+l=N ∧ k=r ∧ i=u ∧ j=v) := by omega
    simp only [he,mul_comm (inv l j)]
  | first x y h g | second x y h g =>
    simp only [exchangeTree,total,h,g]

theorem exchange_fraction (x : Cell) (hx : x.1 ≤ N) (t : Tree) :
    fraction (exchangeTree t) N (exchange N x) = fraction t N x :=
  exchange_pay x hx t 0 0 0 0

theorem exchange_invol (x : Cell) (hx : x.1 ≤ N) : exchange N (exchange N x) = x := by
  simp [exchange,Nat.sub_sub_self hx]

theorem exchange_mem {x : Cell} (hx : x ∈ cells N) : exchange N x ∈ cells N := by
  simp only [exchange,cells,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hx ⊢
  omega

end TapeSymmetry

