import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Basic

def alekseyevStep (q x : ℕ) : ℕ :=
  (x + q ^ 2 / x) / 2

def alekseyevHit (q t : ℕ) : Prop :=
  (alekseyevStep q)^[t] (q ^ 2) = q ∧
  ∀ i : ℕ, i < t → (alekseyevStep q)^[i] (q ^ 2) ≠ q

def alekseyevDrop (q : ℕ) : Prop :=
  0 < q ∧ ∃ k : ℕ, alekseyevHit q (k + 1) ∧ alekseyevHit (q + 1) k

def alekseyevEntries : List (ℕ × ℕ) :=
  [(1984,14),(45904,19),(29977903,29),(226862248179812039,63),
   (446296790519814655,64),(1728559809418909171,66),(6701508294047630105,68),
   (101002758808388906869,72),(90301588682150969903661,82),
   (178336877678380570906580,83),(178336877678380570912544,83),
   (10613823417787443078256323,89),(1255781892287261751206323215,96),
   (9730468973526866305515404627,99)]

def wishpool_target_prop : Prop :=
  (∀ q : ℕ, 0 < q → q ≤ 9730468973526866305515404627 →
    (alekseyevDrop q ↔ q ∈ alekseyevEntries.map Prod.fst)) ∧
  ∀ entry ∈ alekseyevEntries,
    alekseyevHit entry.1 entry.2 ∧ alekseyevHit (entry.1 + 1) (entry.2 - 1)
