module

public import FourTermBound.DVCongruence

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ

def cube (n q : ℕ) : Finset (Pt n) := Fintype.piFinset fun _ => Ico 0 (q:ℤ)

def Cyclic {n : ℕ} (q : ℕ) (f : Pt n → ℝ) :=
  ∀ x y, Matches q x y → f x = f y

variable {n q M : ℕ} {x y : Pt n}

lemma cube_mem : x ∈ cube n q ↔ ∀ i, 0 ≤ x i ∧ x i < q := by
  simp [cube,Fintype.mem_piFinset]

lemma cube_nonempty (n : ℕ) (h : 0 < q) : (cube n q).Nonempty :=
  ⟨0,cube_mem.mpr fun _ => ⟨le_refl _,by simpa using (show (0:ℤ) < q by omega)⟩⟩

lemma cube_card (n q : ℕ) : (cube n q).card = q^n := by
  simp [cube,Fintype.card_piFinset,Int.card_Ico]

lemma rems_mem (h : 0 < q) (x : Pt n) : rems q x ∈ cube n q := rems_in h x

lemma fixed (hx : x ∈ cube n q) : rems q x = x := by
  funext i
  exact Int.emod_eq_of_lt ((cube_mem.mp hx i).1) ((cube_mem.mp hx i).2)

lemma cube_unique (hx : x ∈ cube n q) (hy : y ∈ cube n q) (h : Matches q x y) : x = y :=
  (fixed hx).symm.trans (((matches_iff _ _ _).mp h).trans (fixed hy))

lemma shift_avg (hq : 0 < q) {f : Pt n → ℝ} (hf : Cyclic q f) (t : Pt n) :
    avg (cube n q) (fun z => f (z+t)) = avg (cube n q) f := by
  let φ (z : Pt n) := rems q (z+t)
  have hφ : Set.InjOn φ (cube n q) := by
    intro a ha b hb he
    exact cube_unique ha hb ((matches_iff q (a+t) (b+t) |>.mpr he).cancel)
  have he : (cube n q).image φ = cube n q :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun _ _ => rems_mem hq _)
      (card_image_of_injOn hφ).ge
  apply (avg.congr (g:=fun z => f (φ z)) (fun z _ => hf _ _ (match_rems _ _).symm)).trans
  rw [avg,avg,← sum_image hφ,he]

lemma cyclic_larger {f : Pt n → ℝ} (hf : Cyclic q f) (hd : q ∣ M) : Cyclic M f :=
  fun _ _ h => hf _ _ (h.mod hd)

theorem lift_avg (hq : 0 < q) (hM : 0 < M) (hd : q ∣ M)
    {f : Pt n → ℝ} (hf : Cyclic q f) :
    avg (cube n M) f = avg (cube n q) f := by
  have h₁ (x : Pt n) : avg (cube n q) (fun y => f (x+y)) = avg (cube n q) f := by
    simpa only [add_comm x] using shift_avg hq hf x
  have h₂ (y : Pt n) := shift_avg hM (cyclic_larger hf hd) y
  have he := avg.commute (cube n M) (cube n q) (fun x y => f (x+y))
  simpa only [h₁,h₂,avg.const (cube_nonempty n hq),avg.const (cube_nonempty n hM)] using he.symm

lemma match_avg (hq : 0 < q) (y : Pt n) (c : ℝ) :
    avg (cube n q) (fun x => if Matches q x y then c else 0) = c / (q:ℝ)^n := by
  rw [avg,← sum_filter]
  have he : (cube n q).filter (fun x => Matches q x y) = {rems q y} := by
    ext x
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => cube_unique h.1 (rems_mem hq y) (h.2.trans (match_rems _ _).symm),
      by rintro rfl; exact ⟨rems_mem hq _,match_rems _ _⟩⟩
  rw [he,sum_singleton,cube_card,Nat.cast_pow]

end DQ
end FourTerm
