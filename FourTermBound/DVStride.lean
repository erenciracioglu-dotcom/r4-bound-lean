module

public import FourTermBound.DVLinearCut
public import FourTermBound.DVRows

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


namespace Stride

def len (H g : ℕ) (r : ℤ) : ℕ := (((H:ℤ)-r-1)/g).toNat+1

variable {g H : ℕ} {r : ℤ}

lemma spec (hr : 0 ≤ r) (hr' : r < g) (hh : g ≤ H) (u : ℤ) :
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

lemma len_bounds (hr : 0 ≤ r) (hr' : r < g) (hh : g ≤ H) :
    H ≤ 2*g*len H g r ∧ g*len H g r ≤ 2*H := by
  have hl : 1 ≤ (len H g r:ℤ) := by unfold len; omega
  have h := (spec hr hr' hh (len H g r - 1)).mp ⟨by omega,by omega⟩
  have hu := (spec hr hr' hh (len H g r)).mpr
  have ho : (H:ℤ) ≤ r + g*len H g r := by
    by_contra! h'
    exact (lt_irrefl _ (hu ⟨by positivity,h'⟩).2).elim
  have hv := mul_le_mul_of_nonneg_left hl (Int.natCast_nonneg g)
  rw [mul_sub,mul_one] at h
  constructor
  · have he : (H:ℤ) ≤ 2*g*(len H g r:ℤ) := by rw [mul_assoc];omega
    exact_mod_cast he
  · have he : (g:ℤ)*len H g r ≤ 2*H := by omega
    exact_mod_cast he

variable (I : Box) (g : ℕ) (t : Pt I.n)

abbrev box : Box where
  n := I.n
  H i := len (I.H i) g (Smoothing.rems g t i)
  pos _ := Nat.succ_pos _

def scale : Pt I.n →+ Pt I.n where
  toFun u i := (g:ℤ)*u i
  map_zero' := by funext; simp
  map_add' _ _ := by funext; simp [mul_add]

variable {I g t}

lemma mem_iff (hg : 0 < g) (hh : ∀ i, g ≤ I.H i) (u : Pt I.n) :
    u ∈ (box I g t).sites ↔ Smoothing.rems g t + scale I g u ∈ I.sites := by
  rw [Box.mem,Box.mem]
  apply forall_congr'
  intro i
  have hp : 0 < (g:ℤ) := by omega
  exact spec (Int.emod_nonneg (t i) hp.ne') (Int.emod_lt_of_pos _ hp) (hh i) _

def cut (t : Pt I.n) (hg : 0 < g) (hh : ∀ i, g ≤ I.H i) : Cut (box I g t) I where
  base := Smoothing.rems g t
  lin := scale I g
  into u hu := (mem_iff hg hh u).mp hu
  inj u _ v _ e := by
    have eq := add_left_cancel e
    funext i
    exact mul_left_cancel₀ (by omega : (g:ℤ) ≠ 0) (congrFun eq i)

open Smoothing
lemma residue (t : Pt I.n) (hg : 0 < g) (hh : ∀ i, g ≤ I.H i) (u : Pt (box I g t).n) :
    Matches g ((cut t hg hh).atPt u) t := by
  rw [matches_iff]
  funext i
  change (t i % (g:ℤ) + g * u i) % g = _
  rw [Int.add_mul_emod_self_left,Int.emod_emod]
  rfl

lemma covers (hg : 0 < g) (hh : ∀ i, g ≤ I.H i) {x : Pt I.n} (hx : x ∈ I.sites)
    (h : Matches g x t) : ∃ u ∈ (box I g t).sites, (cut t hg hh).atPt u = x := by
  have he : (cut t hg hh).atPt (fun i => x i / (g:ℤ)) = x := by
    rw [matches_iff] at h
    funext i
    change rems g t i + (g:ℤ)*(x i/g) = x i
    rw [← h]
    exact Int.emod_add_mul_ediv _ _
  refine ⟨_,(mem_iff hg hh _).mpr ?_,he⟩
  change (cut t hg hh).atPt (fun i => x i / (g:ℤ)) ∈ I.sites
  rwa [he]

end Stride
end FourTerm
