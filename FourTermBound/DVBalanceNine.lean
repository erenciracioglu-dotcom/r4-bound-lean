module

public import FourTermBound.DVFiveUnit
public import FourTermBound.DVRemoveScale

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

lemma five_same (b : Fin 9 → ℕ) :
    ∃ (I : Fin 5 ↪ Fin 9) (v : ℕ), ∀ j, b (I j) % 2 = v := by
  let P := fun i => b i % 2 = 0
  have hh := card_filter_add_card_filter_not (s:=univ) P
  rw [card_univ,Fintype.card_fin] at hh
  have he : ∃ (S : Finset (Fin 9)) (v : ℕ), 5 ≤ S.card ∧ ∀ i ∈ S, b i % 2 = v := by
    by_cases h : 5 ≤ (univ.filter P).card
    · exact ⟨_,0,h,fun _ hi => (mem_filter.mp hi).2⟩
    · refine ⟨univ.filter (fun i => ¬ P i),1,by omega,fun i hi => ?_⟩
      have ht := (mem_filter.mp hi).2
      unfold P at ht
      omega
  obtain ⟨S,v,hS,hs⟩ := he
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin 5) ≤
      Fintype.card S by simpa using hS)
  exact ⟨⟨fun i => (f i).val,fun _ _ h => f.injective (Subtype.ext h)⟩,v,fun i => hs _ (f i).property⟩

lemma balance (hp : p.Prime) (e K : ℕ) {a u : Pt 5} {k b : Fin 5 → ℕ}
    (ha : ∀ i, a i = p^(b i) * u i) (hu : ∀ i, ¬ (p:ℤ) ∣ u i)
    (hk : ∀ i, k i * 2 + b i = K) :
    ∃ y, ¬ Matches p y 0 ∧ (p:ℤ)^e ∣ weighted a y := by
  obtain ⟨x,hx,hz⟩ := five_units hp e u hu
  let z : Pt 5 := fun i => p^(k i) * x i
  have he : weighted a z = (p:ℤ)^K * weighted u x := by
    rw [weighted,weighted,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [ha,← hk i,pow_add,pow_mul]
    unfold z
    ring
  obtain ⟨j,hj⟩ := primitive_entry hx
  have ht : ¬ (p:ℤ)^(k j + 1) ∣ z j := by
    unfold z
    rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0))]
    exact hj
  apply remove_scale hp _ ht
  rw [he,pow_add]
  exact mul_dvd_mul (pow_dvd_pow _ (by have := hk j; omega)) hz

end CY
end FourTerm
