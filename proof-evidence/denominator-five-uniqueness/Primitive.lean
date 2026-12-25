import Target
import GeneralScaling

namespace FifthPair

def unique (n : Nat) : Prop :=
  ∃ t, sunFifthPair n t ∧ ∀ u, sunFifthPair n u → u = t

theorem unique_sixteen (n : Nat) : unique (16*n) ↔ unique n := by
  let e := Quartics.scalingEquiv (m:=5) (by decide) n
  constructor
  · rintro ⟨t, ht, only⟩
    have hv : sunFifthPair n (Quartics.shrink t) := (e.symm ⟨t, ht⟩).property
    refine ⟨Quartics.shrink t, hv, fun u hu => ?_⟩
    rw [← Quartics.leftInverse u, only (Quartics.scale u) ((Quartics.scale_iff 5 n u).2 hu)]
  · rintro ⟨u, hu, only⟩
    refine ⟨Quartics.scale u, (Quartics.scale_iff 5 n u).2 hu, fun t ht => ?_⟩
    have hv : sunFifthPair n (Quartics.shrink t) := (e.symm ⟨t, ht⟩).property
    rw [← Quartics.rightInverse (m:=5) (n:=n) (by decide) ht, only (Quartics.shrink t) hv]

def primitiveStatement : Prop := ∀ n, n % 16 ≠ 0 → unique n → n = 8

theorem reduce_target : wishpool_target_prop ↔ primitiveStatement := by
  change (∀ n, unique n → n=0 ∨ ∃ k, n=2^(4*k+3)) ↔ _
  constructor
  · intro full n hn hu
    rcases full n hu with hzero | ⟨k,eq⟩
    · omega
    · cases k with
      | zero => exact eq
      | succ k =>
        have multiple : n = 16 * 2^(4*k+3) := by
          rw [eq, show 4*(k+1)+3 = 4+(4*k+3) by omega, Nat.pow_add]
        omega
  · intro primitive n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hu
      by_cases hzero : n = 0
      · exact Or.inl hzero
      by_cases divisible : n % 16 = 0
      · have eq : n = 16 * (n / 16) := by omega
        have smaller : n / 16 < n := by omega
        have reduced : unique (n / 16) := (unique_sixteen _).mp (eq ▸ hu)
        rcases ih (n / 16) smaller reduced with zero | ⟨k,large⟩
        · omega
        · right
          refine ⟨k+1,?_⟩
          rw [eq,large,show 4*(k+1)+3 = 4+(4*k+3) by omega, Nat.pow_add 2 4]
      · exact Or.inr ⟨0,primitive n divisible hu⟩

theorem unique_of_eight (h : unique 8) (k : Nat) : unique (2^(4*k+3)) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show 4*(k+1)+3 = 4+(4*k+3) by omega, Nat.pow_add 2 4]
    exact (unique_sixteen _).mpr ih

end FifthPair
