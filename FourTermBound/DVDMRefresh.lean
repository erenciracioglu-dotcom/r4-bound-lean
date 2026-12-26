module

public import FourTermBound.DVDMActive

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E K
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}



namespace Strip

def ticks (I : Box) (j : Fin I.n) := Ico (0:ℤ) (I.H j:ℤ)

lemma size (j : Fin I.n) : (ticks I j).card = I.H j := by simp [ticks,Int.card_Ico]

lemma nonempty (j : Fin I.n) : (ticks I j).Nonempty := card_pos.mp (by rw [size];exact I.pos j)

def swapTick (j : Fin I.n) (y : Pt I.n × ℤ) := (Function.update y.1 j y.2,y.1 j)

lemma involution (j : Fin I.n) : Function.Involutive (swapTick (I:=I) j) := by
  intro y
  simp [swapTick]

lemma into (j : Fin I.n) {y : Pt I.n × ℤ} (h : y ∈ I.sites ×ˢ ticks I j) :
    swapTick (I:=I) j y ∈ I.sites ×ˢ ticks I j := by
  obtain ⟨hx,ht⟩ := mem_product.mp h
  refine mem_product.mpr ⟨(I.mem _).mpr ?_,mem_Ico.mpr ((I.mem _).mp hx j)⟩
  intro i
  by_cases hh : i = j
  · subst i
    simpa [swapTick] using mem_Ico.mp ht
  simpa [swapTick,hh] using (I.mem _).mp hx i

lemma refresh (j : Fin I.n) (g : Pt I.n → ℝ) :
    avg I.sites g = avg I.sites (fun i => avg (ticks I j) (fun t => g (Function.update i j t))) := by
  have he : ∑ y ∈ I.sites ×ˢ ticks I j, g y.1 =
      ∑ y ∈ I.sites ×ˢ ticks I j, g (Function.update y.1 j y.2) := by
    symm
    apply sum_nbij' (swapTick (I:=I) j) (swapTick (I:=I) j)
    · exact fun _ h => into j h
    · exact fun _ h => into j h
    · exact fun _ _ => involution j _
    · exact fun _ _ => involution j _
    · exact fun _ _ => rfl
  rw [sum_product,sum_product] at he
  calc
    _ = avg I.sites (fun i => avg (ticks I j) (fun _ => g i)) := by
      simp only [avg.const (nonempty j)]
    _ = _ := by
      simp only [avg,div_eq_mul_inv,← sum_mul,he]

end Strip
end DT
end FourTerm
