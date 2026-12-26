module

public import FourTermBound.DVActual
public import FourTermBound.DVReindex

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing

namespace Stride
variable {H g : ℕ} {r : ℤ}

/-- Only the first point needs to fit. The stride can exceed the whole side. -/
lemma spec_fit (hr : 0 ≤ r) (hs : r < g) (hh : r < H) (u : ℤ) :
    0 ≤ u ∧ u < len H g r ↔ 0 ≤ r+g*u ∧ r+g*u < H := by
  have hg : 0 < (g:ℤ) := by omega
  have hd : 0 ≤ ((H:ℤ)-r-1)/g := Int.ediv_nonneg (by omega) hg.le
  have he : u < (len H g r:ℤ) ↔ u*g ≤ (H:ℤ)-r-1 := by
    rw [len,Nat.cast_add,Nat.cast_one,Int.toNat_of_nonneg hd,← Int.le_ediv_iff_mul_le hg]
    omega
  rw [he,mul_comm u]
  constructor
  · rintro ⟨hu,h⟩
    exact ⟨add_nonneg hr (mul_nonneg hg.le hu),by omega⟩
  · rintro ⟨h₁,h₂⟩
    refine ⟨?_,by omega⟩
    by_contra! h
    have ht := mul_le_mul_of_nonneg_left (show u ≤ -1 by omega) hg.le
    omega
end Stride

namespace Progressions
variable {n : ℕ} (U : Progressions n) {g : ℕ}

/-- Refine the index interval in each component by one residue class. -/
def refineAt (hg : 0 < g) (z : Pt n) : Progressions n where
  step := U.step*g
  positive := Nat.mul_pos U.positive hg
  base := U.point (rems g z)
  len i := Stride.len (U.len i) g (rems g z i)
  nonempty _ := Nat.succ_pos _

lemma matches_point (g : ℕ) (x z : Pt n) :
    Matches (U.step*g) (U.point x) (U.point z) ↔ Matches g x z := by
  have hs : (U.step:ℤ) ≠ 0 := by exact_mod_cast U.positive.ne'
  apply forall_congr'
  intro i
  change (↑(U.step*g):ℤ) ∣ U.base i + U.step*x i - (U.base i + U.step*z i) ↔ _
  rw [Nat.cast_mul,add_sub_add_left_eq_sub,← mul_sub]
  exact mul_dvd_mul_iff_left hs

lemma fit (hg : 0 < g) {z : Pt n} (hz : z ∈ U.box.sites) (i : Fin n) :
    0 ≤ rems g z i ∧ rems g z i < g ∧ rems g z i < U.len i := by
  have hp : 0 < (g:ℤ) := by omega
  have hu : 0 ≤ z i ∧ z i < U.len i := (U.box.mem _).mp hz i
  refine ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp,?_⟩
  have h := mul_nonneg hp.le (Int.ediv_nonneg hu.1 hp.le)
  have he := Int.emod_add_mul_ediv (z i) g
  unfold rems
  omega

lemma class_support (hg : 0 < g) {z : Pt n} (hz : z ∈ U.box.sites) :
    (U.refineAt hg z).support =
      U.support.filter (fun u => Matches (U.step*g) u (U.point z)) := by
  let r := rems g z
  have e (x : Pt n) :
      (U.refineAt hg z).point x = U.point (fun i => r i + g*x i) := by
    funext i
    simp only [point,refineAt,Nat.cast_mul,r]
    ring
  have h (x : Pt n) : x ∈ (U.refineAt hg z).box.sites ↔
      (fun i => r i + g*x i) ∈ U.box.sites := by
    rw [Box.mem,Box.mem]
    apply forall_congr'
    intro i
    obtain ⟨hr,hs,ht⟩ := U.fit hg hz i
    exact Stride.spec_fit hr hs ht _
  rw [← image_point,← U.image_point]
  ext u
  simp only [mem_filter,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [e,U.matches_point,matches_iff]
    refine ⟨⟨_,(h x).mp hx,rfl⟩,?_⟩
    funext i
    simp only [rems,r,Int.add_mul_emod_self_left,Int.emod_emod]
  · rintro ⟨⟨x,hx,rfl⟩,hx'⟩
    rw [U.matches_point,matches_iff] at hx'
    let y : Pt n := fun i => x i / (g:ℤ)
    have he : (fun i => r i + g*y i) = x := by
      dsimp [r]
      rw [← hx']
      funext i
      exact Int.emod_add_mul_ediv _ _
    exact ⟨y,(h y).mpr (by rwa [he]),by rw [e,he]⟩

end Progressions
end FourTerm
