import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace Quartics

abbrev Quad := Nat × Nat × Nat × Nat

def rep (m n : Nat) : Quad → Prop
  | (a,b,c,d) => m*n = m*(a^4+b^2) + c^4+d^2

def scale : Quad → Quad
  | (a,b,c,d) => (2*a,4*b,2*c,4*d)

def shrink : Quad → Quad
  | (a,b,c,d) => (a/2,b/4,c/2,d/4)

private theorem four_residue : ∀ x : Fin 16, x.val^4 % 16 = x.val%2 := by decide +kernel

private theorem two_residue : ∀ x : Fin 16, x.val^2 % 16 = (x.val%8)^2 % 16 := by decide +kernel

private theorem four_mod (x : Nat) : x^4 % 16 = x%2 := by
  rw [Nat.pow_mod]
  have h := four_residue ⟨x%16,Nat.mod_lt _ (by decide)⟩
  change (x%16)^4 % 16 = x%16%2 at h
  rwa [show x%16%2 = x%2 by omega] at h

private theorem two_mod (x : Nat) : x^2 % 16 = (x%8)^2 % 16 := by
  conv_lhs => rw [Nat.pow_mod]
  have h := two_residue ⟨x%16,Nat.mod_lt _ (by decide)⟩
  change (x%16)^2 % 16 = (x%16%8)^2 % 16 at h
  rwa [show x%16%8 = x%8 by omega] at h

private theorem residue :
    ∀ m : Fin 4, ∀ a : Fin 2, ∀ b : Fin 8, ∀ c : Fin 2, ∀ d : Fin 8,
      ((1+4*m.val)*(a.val+b.val^2)+c.val+d.val^2)%16=0 →
        a.val=0 ∧ b.val%4=0 ∧ c.val=0 ∧ d.val%4=0 := by decide +kernel

theorem coordinates {m n a b c d : Nat} (hm : m%4=1) (h : rep m (16*n) (a,b,c,d)) :
    a%2=0 ∧ b%4=0 ∧ c%2=0 ∧ d%4=0 := by
  have hm16 : m%16 = 1 + 4 * (m%16/4) := by omega
  have aRel : a%2 ≡ a^4 [MOD 16] := by
    simp only [Nat.ModEq, four_mod]
    omega
  have bRel : (b%8)^2 ≡ b^2 [MOD 16] := (two_mod b).symm
  have cRel : c%2 ≡ c^4 [MOD 16] := by
    simp only [Nat.ModEq, four_mod]
    omega
  have dRel : (d%8)^2 ≡ d^2 [MOD 16] := (two_mod d).symm
  have mRel : 1 + 4 * (m%16/4) ≡ m [MOD 16] := hm16 ▸ Nat.mod_modEq _ _
  have sumRel := ((mRel.mul (aRel.add bRel)).add cRel).add dRel
  have original : m*(a^4+b^2)+c^4+d^2 ≡ 0 [MOD 16] := by
    change m*(16*n) = m*(a^4+b^2)+c^4+d^2 at h
    rw [←h]
    simp [Nat.ModEq, Nat.mul_mod]
  have certificate := residue ⟨m%16/4,by omega⟩ ⟨a%2,by omega⟩ ⟨b%8,by omega⟩
    ⟨c%2,by omega⟩ ⟨d%8,by omega⟩ (by
      simpa only [Nat.ModEq,Nat.zero_mod] using sumRel.trans original)
  change a%2=0 ∧ (b%8)%4=0 ∧ c%2=0 ∧ (d%8)%4=0 at certificate
  omega

theorem scale_iff (m n : Nat) (u : Quad) : rep m (16*n) (scale u) ↔ rep m n u := by
  rcases u with ⟨a,b,c,d⟩
  change m*(16*n) = m*((2*a)^4+(4*b)^2)+(2*c)^4+(4*d)^2 ↔
    m*n = m*(a^4+b^2)+c^4+d^2
  have eq₁ : m*(16*n) = 16*(m*n) := by ring
  have eq₂ : m*((2*a)^4+(4*b)^2)+(2*c)^4+(4*d)^2 =
    16*(m*(a^4+b^2)+c^4+d^2) := by ring
  rw [eq₁,eq₂]
  omega

theorem leftInverse (u : Quad) : shrink (scale u) = u := by
  rcases u with ⟨a,b,c,d⟩
  simp only [shrink, scale, Prod.mk.injEq]
  omega

theorem rightInverse {m n : Nat} (hm : m%4=1) {v : Quad} (hv : rep m (16*n) v) :
    scale (shrink v) = v := by
  rcases v with ⟨a,b,c,d⟩
  obtain ⟨ha,hb,hc,hd⟩ := coordinates hm hv
  simp only [shrink,scale,Prod.mk.injEq]
  omega

def scalingEquiv {m : Nat} (hm : m%4=1) (n : Nat) :
    {u : Quad // rep m n u} ≃ {v : Quad // rep m (16*n) v} where
  toFun u := ⟨scale u.val, (scale_iff m n u.val).2 u.property⟩
  invFun v := ⟨shrink v.val, (scale_iff m n (shrink v.val)).1 (by
    rw [rightInverse hm v.property]
    exact v.property)⟩
  left_inv u := Subtype.ext (leftInverse u.val)
  right_inv v := Subtype.ext (rightInverse hm v.property)

theorem not_surjective_when_three {m : Nat} (hm : m%4=3) :
    ∃ n v, rep m (16*n) v ∧ ∀ u, scale u ≠ v := by
  refine ⟨(m+1)/4,(0,2,0,2*m), ?_, ?_⟩
  · have eq : 16*((m+1)/4) = 4*(m+1) := by omega
    change m*(16*((m+1)/4)) = m*(0^4+2^2)+0^4+(2*m)^2
    rw [eq]
    ring
  · rintro ⟨a,b,c,d⟩ eq
    have even : 4*b=2 := by
      exact congrArg (fun t : Quad => t.2.1) eq
    omega

end Quartics
