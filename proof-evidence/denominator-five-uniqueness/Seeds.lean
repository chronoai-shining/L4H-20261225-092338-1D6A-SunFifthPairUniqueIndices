import Primitive
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.ProdSigma

abbrev SunFifthCounts.Pair := Nat × Nat
abbrev SunFifthCounts.Quad := Nat × Nat × Nat × Nat

def SunFifthCounts.score (p : SunFifthCounts.Pair) : Nat := p.1 ^ 4 + p.2 ^ 2

def SunFifthCounts.left : List SunFifthCounts.Pair :=
  ((List.range 4) ×ˢ (List.range 11)).filter fun p => decide (SunFifthCounts.score p ≤ 100)

def SunFifthCounts.right : List SunFifthCounts.Pair :=
  ((List.range 5) ×ˢ (List.range 23)).filter fun p =>
    decide (SunFifthCounts.score p ≤ 500 ∧ SunFifthCounts.score p % 5 = 0)

def SunFifthCounts.combine (p : SunFifthCounts.Pair × SunFifthCounts.Pair) : SunFifthCounts.Quad :=
  (p.1.1, p.1.2, p.2.1, p.2.2)

theorem SunFifthCounts.combine_injective : Function.Injective SunFifthCounts.combine := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h
  simp only [SunFifthCounts.combine, Prod.mk.injEq] at h ⊢
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

def SunFifthCounts.entries (n : Nat) : List SunFifthCounts.Quad :=
  ((SunFifthCounts.left ×ˢ SunFifthCounts.right).filter fun p => decide (5 * n = 5 * SunFifthCounts.score p.1 + SunFifthCounts.score p.2)).map SunFifthCounts.combine

theorem SunFifthCounts.entries_nodup (n : Nat) : (SunFifthCounts.entries n).Nodup := by
  apply List.Nodup.map SunFifthCounts.combine_injective
  apply List.Nodup.filter
  exact List.Nodup.product
    (List.Nodup.filter _ (List.Nodup.product List.nodup_range List.nodup_range))
    (List.Nodup.filter _ (List.Nodup.product List.nodup_range List.nodup_range))

theorem SunFifthCounts.mem_entries {n : Nat} (hn : n ≤ 100) (t : SunFifthCounts.Quad) :
    t ∈ SunFifthCounts.entries n ↔ sunFifthPair n t := by
  rcases t with ⟨a, b, c, d⟩
  constructor
  · intro h
    obtain ⟨p,hp,eq⟩ := List.mem_map.mp h
    have same : p = ((a,b),(c,d)) := SunFifthCounts.combine_injective eq
    subst p
    simpa only [sunFifthPair, SunFifthCounts.score, Nat.add_assoc] using of_decide_eq_true (List.mem_filter.mp hp).2
  · intro h
    change 5 * n = 5 * (a ^ 4 + b ^ 2) + c ^ 4 + d ^ 2 at h
    have l : a ^ 4 + b ^ 2 ≤ 100 := by omega
    have r : c ^ 4 + d ^ 2 ≤ 500 := by omega
    have divisibility : (c ^ 4 + d ^ 2) % 5 = 0 := by omega
    have ha : a < 4 := by
      by_contra! large
      have hp := Nat.pow_le_pow_left large 4
      omega
    have hb : b < 11 := by
      by_contra! large
      have hp := Nat.pow_le_pow_left large 2
      omega
    have hc : c < 5 := by
      by_contra! large
      have hp := Nat.pow_le_pow_left large 4
      omega
    have hd : d < 23 := by
      by_contra! large
      have hp := Nat.pow_le_pow_left large 2
      omega
    refine List.mem_map.mpr ⟨((a,b), (c,d)), List.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
    · simp only [SunFifthCounts.left, SunFifthCounts.right, List.mem_product, List.mem_filter, List.mem_range,
        SunFifthCounts.score]
      exact ⟨⟨⟨ha, hb⟩, decide_eq_true l⟩, ⟨⟨hc, hd⟩, decide_eq_true ⟨r, divisibility⟩⟩⟩
    · apply decide_eq_true
      simpa only [SunFifthCounts.score, Nat.add_assoc] using h

theorem FifthPair.unique_eight : unique 8 := by
  have e : SunFifthCounts.entries 8 = [(0,2,2,2)] := by decide +kernel
  have corr := SunFifthCounts.mem_entries (n:=8) (by decide)
  refine ⟨(0,2,2,2), (corr _).mp ?_, ?_⟩
  · rw [e]
    exact List.mem_cons_self
  · intro u hu
    have found := (corr _).mpr hu
    rw [e] at found
    exact List.mem_singleton.mp found

theorem FifthPair.unique_family (k : Nat) : unique (2^(4*k+3)) :=
  unique_of_eight unique_eight k

theorem FifthPair.unique_zero : unique 0 := by
  have e : SunFifthCounts.entries 0 = [(0,0,0,0)] := by decide +kernel
  have corr := SunFifthCounts.mem_entries (n:=0) (by decide)
  refine ⟨(0,0,0,0), (corr _).mp ?_, ?_⟩
  · rw [e]
    exact List.mem_cons_self
  · intro u hu
    have found := (corr _).mpr hu
    rw [e] at found
    exact List.mem_singleton.mp found
