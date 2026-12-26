module

public import FourTermBound.DVLinePairs

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid CX
namespace DN.Stretch
variable {n m : ℕ} {E L : ℝ}



variable {α : Type} {Y : Finset α} {N : ℕ} {g : ℝ → α}

lemma two_hits (hY : Y.card ^ 2 ≤ N)
    (h : ∀ j : ℕ, j ≤ 2*N → g j ∈ Y) :
    ∃ i j : ℝ, 0 ≤ i ∧ i < j ∧ g i = g j ∧ g (2*i) = g (2*j) := by
  let F (j : ℕ) := (g j,g (2*j))
  have hc : (Y ×ˢ Y).card < (range (N+1)).card := by rw [card_product,card_range,← sq];omega
  have ht (j) (hj : j ∈ range (N+1)) : F j ∈ Y ×ˢ Y := by
    rw [mem_range] at hj
    refine mem_product.mpr ⟨h j (by omega),?_⟩
    simpa using h (2*j) (by omega)
  obtain ⟨i,_,j,_,hij,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hc (f:=F) ht
  have h₁ : g i = g j := congrArg Prod.fst he
  have h₂ : g (2*i) = g (2*j) := congrArg Prod.snd he
  rcases lt_or_gt_of_ne hij with hh | hh
  · exact ⟨i,j,by positivity,by exact_mod_cast hh,h₁,h₂⟩
  exact ⟨j,i,by positivity,by exact_mod_cast hh,h₁.symm,h₂.symm⟩

lemma freeze (hY : Y.card ^ 2 ≤ N)
    (h : ∀ j : ℕ, j ≤ 2*N → g j ∈ Y)
    (readout : α → ℝ) (hf : LineQuad (fun t => readout (g t))) :
    readout (g 0) = readout (g 1) := by
  obtain ⟨i,j,hi,hij,he,ht⟩ := two_hits hY h
  exact hf.equal hi hij (congrArg readout he) (congrArg readout ht)

end DN.Stretch
end FourTerm
