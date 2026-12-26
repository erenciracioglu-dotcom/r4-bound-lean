module

public import FourTermBound.DVRandomLaw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace avg
variable {ι α β : Type} [Fintype ι] [DecidableEq ι] {s : Finset α} {t : Finset β}

lemma redraw (ht : t.Nonempty) (σ : α × β → α × β)
    (h : ∀ u ∈ s ×ˢ t, σ u ∈ s ×ˢ t) (hi : Function.Involutive σ)
    (f : α → ℝ) :
    avg s (fun x => avg t (fun z => f (σ (x,z)).1)) = avg s f := by
  have he : (∑ u ∈ s ×ˢ t, f (σ u).1) = ∑ u ∈ s ×ˢ t, f u.1 := by
    apply sum_bij (fun u _ => σ u)
    · exact h
    · exact fun _ _ _ _ he => hi.injective he
    · exact fun u hu => ⟨σ u,h u hu,hi u⟩
    · intros;rfl
  rw [sum_product,sum_product] at he
  calc
    _ = avg s (fun x => avg t (fun _ => f x)) := by
      simp only [avg,div_eq_mul_inv,← sum_mul,he]
    _ = _ := by simp_rw [avg.const ht]

def exchange (i : ι) (u : (ι → α) × α) : (ι → α) × α :=
  (Function.update u.1 i u.2,u.1 i)

lemma refresh (S : ι → Finset α) (hs : (Fintype.piFinset S).Nonempty)
    (i : ι) (f : (ι → α) → ℝ) :
    avg (Fintype.piFinset S) (fun x => avg (S i) (fun z => f (Function.update x i z))) =
      avg (Fintype.piFinset S) f := by
  apply redraw (Fintype.piFinset_nonempty.mp hs i) (exchange i) _ _ f
  · intro u hu
    obtain ⟨hx,hz⟩ := mem_product.mp hu
    have hh := Fintype.mem_piFinset.mp hx
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,hh i⟩
    intro j
    by_cases h : j = i
    · subst j
      simpa [exchange] using hz
    · simpa [exchange,h] using hh j
  · rintro ⟨x,z⟩
    simp [exchange]

end avg
end FourTerm
