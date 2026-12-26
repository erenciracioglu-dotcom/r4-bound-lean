module

public import FourTermBound.DVUnitStart

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

lemma units_scalar (hp : p.Prime) (e : ℕ) {a b c d f : ℤ}
    (ha : ¬ (p:ℤ) ∣ a) (hb : ¬ (p:ℤ) ∣ b) (hc : ¬ (p:ℤ) ∣ c)
    (hd : ¬ (p:ℤ) ∣ d) (hf : ¬ (p:ℤ) ∣ f) :
    ∃ u w x y t : ℤ, ¬ (p:ℤ) ∣ u ∧
      (p:ℤ)^e ∣ u^2*a + (w^2*b + x^2*c + y^2*d + t^2*f) := by
  by_cases h₂ : p = 2
  · subst p
    simp only [Nat.cast_ofNat] at ha hb hc hd hf
    obtain ⟨w,x,y,t,ht⟩ := even_units ha hb hc hd hf
    obtain ⟨u,hu,h⟩ := lift_root hp (s:=1) (d:=a) (a:=a)
      (b:=w^2*b + x^2*c + y^2*d + t^2*f) (by simpa using ha) (by norm_num) (by
        norm_num; exact ht) e
    exact ⟨u,w,x,y,t,hu,h⟩
  · obtain ⟨w,x,h⟩ := odd_units hp h₂ (a:=a) hb hc
    have h₂' : ¬ (p:ℤ) ∣ 2 := by
      have h' : ¬ p ∣ 2 := fun h => h₂ ((Nat.le_of_dvd (by decide) h).antisymm hp.two_le)
      exact_mod_cast h'
    obtain ⟨u,hu,ht⟩ := lift_root hp (s:=0) (a:=a) (b:=w^2*b+x^2*c)
      (no_div_product hp h₂' ha) (by simp) (by simpa using h) e
    exact ⟨u,w,x,0,0,hu,by simpa using ht⟩

theorem five_units (hp : p.Prime) (e : ℕ) (a : Pt 5) (h : ∀ i, ¬ (p:ℤ) ∣ a i) :
    ∃ x, ¬ Matches p x 0 ∧ (p:ℤ)^e ∣ weighted a x := by
  obtain ⟨u,w,x,y,t,hu,ht⟩ := units_scalar hp e (h 0) (h 1) (h 2) (h 3) (h 4)
  refine ⟨![u,w,x,y,t],fun h' => hu (Matches.zero_iff.mp h' 0),?_⟩
  simpa [weighted,Fin.sum_univ_succ,add_assoc] using ht

end CY
end FourTerm
