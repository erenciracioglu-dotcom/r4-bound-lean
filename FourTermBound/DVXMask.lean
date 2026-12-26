module

public import FourTermBound.DVXKinds
public import FourTermBound.DVXKernelTest
public import FourTermBound.DVDBFocusMask

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
open Grid Matrix
namespace DX
open DG DG.Pairing DC DI.Sample DB CZ ShiftRoth
variable {J : Box} {b κ : ℝ} {nb nb' : ℕ} [NeZero nb] [NeZero nb']

/-- A tested function may be given a larger coefficient bound. -/
lemma tested_raise {n : ℕ} {f : Pt n → ℝ} {d k : ℕ} {C C' L : ℝ}
    (h : Tested n f d k C L) (hC : C ≤ C') : Tested n f d k C' L := by
  obtain ⟨d',k',F,g,hd,hk,hs,hv⟩ := h
  exact ⟨d',k',F,g,hd,hk,hs.mono hC le_rfl,hv⟩

/-- A tested function has values in `[0,1]`. -/
lemma tested_cap {n : ℕ} {f : Pt n → ℝ} {d k : ℕ} {C L : ℝ}
    (h : Tested n f d k C L) (x : Pt n) : 0 ≤ f x ∧ f x ≤ 1 := by
  obtain ⟨d',k',F,g,_,_,_,hv⟩ := h
  rw [← hv]
  exact F.cap _ _

/-- A function on the cyclic group that is a tested function read at the
representative is a focus mask, under the size conditions of a probe. The
kernel of a set of characters costs exactly one horizontal coordinate for
each character, so at most `L^3` of them. -/
theorem mask_of_tested {D : ℕ} {t p L : ℝ} {X : Residue J → ℝ} {g : Pt J.n → ℝ}
    {d k : ℕ} {C Lip : ℝ} (hX : Capped X 1) (hg : Tested J.n g d k C Lip)
    (hgX : ∀ y, X y = g (read J y)) (hp : 10 ≤ p) (hC : 0 ≤ C)
    (hB : 10 ≤ localCost D t/2)
    (hd : (d:ℝ) + L^3 ≤ localCost D t/2) (hk : (k:ℝ) ≤ localCost D t/2)
    (hCB : C ≤ exp (localCost D t/2)) (hpB : 2*p ≤ localCost D t/2)
    (hL : Lip + exp (2*p) ≤ exp (localCost D t/2))
    (hgd : (d:ℝ) + L^3 + 1 ≤ fmt D (complexity t) 120 18)
    (hgk : (k:ℝ) ≤ fmt D (complexity t) 8 1) :
    Focus.Mask D t p L J X := by
  refine ⟨hX,fun Γ K w hK hsize hΓ z => ?_⟩
  obtain ⟨F,V,hf,he⟩ := CZ.kernel_test hK w hΓ hp z (project J)
  have hm : (Γ.card:ℝ) ≤ L^3 := hsize
  have hT : Tested J.n (fun x => kernel Γ K w (project J x + z)) Γ.card 0
      (exp (2*p)) (exp (2*p)) := Tested.of_data V hf he
  have hCc : (0:ℝ) ≤ max C (exp (2*p)) := le_max_of_le_left hC
  have hmul := Tested.mul hCc (tested_raise hg (le_max_left _ _))
    (tested_raise hT (le_max_right _ _))
  obtain ⟨d',k',F',V',hd',hk',hdata,hv⟩ := hmul.data hB
    (by rw [Nat.cast_add]; linarith only [hd,hm])
    (by simpa using hk)
    (max_le hCB (exp_le_exp.mpr hpB)) hL
  refine ⟨d',k',F',V',⟨?_,?_⟩,hdata,fun y => ?_⟩
  · have h1 : (d':ℝ) ≤ (d:ℝ) + Γ.card := by exact_mod_cast hd'
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [h1,hm,hgd]
  · have h1 : (k':ℝ) ≤ k := by exact_mod_cast hk'
    exact h1.trans hgk
  · have hv' : V'.test F' (read J y) =
        g (read J y) * kernel Γ K w (project J (read J y) + z) := hv (read J y)
    rw [hv',project_read,← hgX]

omit [NeZero nb'] in
/-- Every product of left pieces of the family of a list of kinds is a
focus mask, under the size conditions of a probe. -/
theorem kind_mask (hS : Sized J b κ nb) (S : Finset (Kind J b)) {n : ℕ}
    (i : Fin n → Option ({k // k ∈ S} × (ZMod nb × ZMod nb' × Padded J)))
    {D : ℕ} {t p L : ℝ} (hp : 10 ≤ p) (hB : 10 ≤ localCost D t/2)
    (hd : (n:ℝ) * ((2*(⌊DG.Model.sharpRank b⌋₊ + J.n) : ℕ) : ℝ) + L^3 ≤ localCost D t/2)
    (hk : (n:ℝ) ≤ localCost D t/2)
    (hE : exp (4*b^185+κ) ≤ exp (localCost D t/2)) (hpB : 2*p ≤ localCost D t/2)
    (hL : (n:ℝ) * exp (4*b^185+κ) + exp (2*p) ≤ exp (localCost D t/2))
    (hgd : (n:ℝ) * ((2*(⌊DG.Model.sharpRank b⌋₊ + J.n) : ℕ) : ℝ) + L^3 + 1 ≤
      fmt D (complexity t) 120 18)
    (hgk : (n:ℝ) ≤ fmt D (complexity t) 8 1) :
    Focus.Mask D t p L J (fun x => ∏ j, (kindFamily hS nb' S).left (i j) x) := by
  choose g hg hgl using fun j => kind_left (nb' := nb') hS S (i j)
  have hprod := Tested.prod univ g (fun _ => 2*(⌊DG.Model.sharpRank b⌋₊ + J.n))
    (fun _ => 1) (fun _ => exp (4*b^185+κ)) (exp_pos _).le (fun j _ => hg j)
  have hprod' : Tested J.n (fun x => ∏ j, g j x)
      (n * (2*(⌊DG.Model.sharpRank b⌋₊ + J.n))) n
      (exp (4*b^185+κ)) ((n:ℝ) * exp (4*b^185+κ)) :=
    hprod.mono (by simp) (by simp) (by simp)
  have hcap : ∀ j x, 0 ≤ g j x ∧ g j x ≤ 1 := fun j => tested_cap (hg j)
  refine mask_of_tested ⟨fun y => prod_nonneg fun j _ => ?_,
      fun y => (prod_le_prod₀ (fun j _ => ?_) (fun j _ => ?_) :
        ∏ j, (kindFamily hS nb' S).left (i j) y ≤ ∏ _j : Fin n, (1:ℝ)).trans_eq
          prod_const_one⟩ hprod'
    (fun y => prod_congr rfl fun j _ => hgl j y) hp (exp_pos _).le hB
    (by rw [Nat.cast_mul]; exact hd) hk hE hpB hL (by rw [Nat.cast_mul]; exact hgd) hgk
  · rw [hgl j y]
    exact (hcap j _).1
  · rw [hgl j y]
    exact (hcap j _).1
  · rw [hgl j y]
    exact (hcap j _).2

end DX
end FourTerm
