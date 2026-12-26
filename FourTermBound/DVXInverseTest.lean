module

public import FourTermBound.DVXInverse
public import FourTermBound.DVXTranslate
public import FourTermBound.DVDCMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DX
open DG DC
variable {J : Box} {b : ℝ} {D : ℕ} {W : Residue J → ℝ}

/-- The four copies of each side of the cyclic box inside the padded side. -/
abbrev Copies (J : Box) := Fin J.n → Fin 4

def offset (J : Box) (k : Copies J) : Pt J.n := fun i => (J.H i:ℤ) * ((k i).val:ℤ)

def glue (J : Box) (y : Residue J) (k : Copies J) : Padded J :=
  fun i => (((y i).val + J.H i * (k i).val : ℕ) : ZMod (4*J.H i))

def sect (J : Box) (z : Padded J) : Pt J.n := fun i => ((z i).val:ℤ)

lemma pad_sect (J : Box) (z : Padded J) : pad J (sect J z) = z := by
  funext i
  change ((((z i).val:ℕ):ℤ) : ZMod (4*J.H i)) = z i
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

lemma glue_val (J : Box) (y : Residue J) (k : Copies J) (i : Fin J.n) :
    (glue J y k i).val = (y i).val + J.H i * (k i).val := by
  apply ZMod.val_natCast_of_lt
  have h1 := ZMod.val_lt (y i)
  have h2 : (k i).val ≤ 3 := Nat.lt_succ_iff.mp (k i).isLt
  have h3 : J.H i * (k i).val ≤ J.H i * 3 := Nat.mul_le_mul_left _ h2
  omega

lemma sect_glue (J : Box) (y : Residue J) (k : Copies J) :
    sect J (glue J y k) = read J y + offset J k := by
  funext i
  change (((glue J y k i).val:ℕ):ℤ) = (((y i).val:ℕ):ℤ) + (J.H i:ℤ) * ((k i).val:ℤ)
  rw [glue_val]
  push_cast
  ring

lemma lower_glue (J : Box) (y : Residue J) (k : Copies J) : lower J (glue J y k) = y := by
  funext i
  change ZMod.castHom (dvd_mul_left (J.H i) 4) (ZMod (J.H i))
    (((y i).val + J.H i * (k i).val : ℕ) : ZMod (4*J.H i)) = y i
  rw [map_natCast,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,
    ZMod.natCast_zmod_val]

lemma glue_inj (J : Box) :
    Function.Injective (fun p : Residue J × Copies J => glue J p.1 p.2) := by
  rintro ⟨y,k⟩ ⟨y',k'⟩ he
  have hv (i : Fin J.n) : (y i).val + J.H i * (k i).val = (y' i).val + J.H i * (k' i).val := by
    rw [← glue_val,← glue_val]
    exact congrArg ZMod.val (congrFun he i)
  have hy (i : Fin J.n) : (y i).val = (y' i).val := by
    have ht := congrArg (fun t => t % J.H i) (hv i)
    simp only [Nat.add_mul_mod_self_left] at ht
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt _),Nat.mod_eq_of_lt (ZMod.val_lt _)] at ht
  have hk (i : Fin J.n) : (k i).val = (k' i).val := by
    have ht := hv i
    rw [hy i] at ht
    exact Nat.eq_of_mul_eq_mul_left (J.pos i) (Nat.add_left_cancel ht)
  exact Prod.ext (funext fun i => ZMod.val_injective _ (hy i)) (funext fun i => Fin.ext (hk i))

lemma glue_card (J : Box) :
    Fintype.card (Residue J × Copies J) = Fintype.card (Padded J) := by
  rw [Fintype.card_prod,group_size,J.card,padded_card,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin,mul_comm]
  congr 1
  simp

lemma glue_bij (J : Box) :
    Function.Bijective (fun p : Residue J × Copies J => glue J p.1 p.2) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨glue_inj J,glue_card J⟩

/-- A sum over the padded group, read copy by copy. -/
lemma sum_copies (J : Box) (Φ : Padded J → ℝ) :
    (∑ z, Φ z) = ∑ k : Copies J, ∑ y : Residue J, Φ (glue J y k) := by
  rw [← Fintype.sum_bijective (fun p : Residue J × Copies J => glue J p.1 p.2) (glue_bij J)
    (fun p => Φ (glue J p.1 p.2)) Φ (fun _ => rfl),Fintype.sum_prod_type,sum_comm]

/-- The inverse theorem on the cyclic group, in the form of a test read on
the integer representatives. -/
theorem cyclic_inverse (h : DG.Model.SmallDoubling D) (hb : 100 ≤ b) (hd : (D:ℝ) ≤ b)
    (hn : 0 < J.n) (hi : (J.n:ℝ) ≤ b) (hw : ∀ y, |W y| ≤ 1)
    (hc : exp (-(b^40)) ≤ (dual J).cube (fun y => (W y:ℂ))) :
    ∃ (m : ℕ) (F : Test m 1) (g : Orbit J.n m 1), Data F (4*b^185) ∧
      exp (-(b^172)) ≤ |av fun y => W y * g.test F (read J y)| := by
  obtain ⟨m,F,g,hF,hr⟩ := (periodic_found h hb hd hn hi hw hc).recover
    (a := sect J) (fun _ => hw _) (pad_sect J)
  have hP : (0:ℝ) < Fintype.card (Padded J) := by exact_mod_cast Fintype.card_pos
  have hR : (0:ℝ) < Fintype.card (Residue J) := by exact_mod_cast Fintype.card_pos
  rw [avg,card_univ,abs_div,Nat.abs_cast,le_div_iff₀ hP,sum_copies] at hr
  simp only [lower_glue,sect_glue] at hr
  have hcard : (Fintype.card (Padded J):ℝ) =
      Fintype.card (Copies J) * Fintype.card (Residue J) := by
    rw [← glue_card,Fintype.card_prod]
    push_cast
    ring
  by_contra hne
  push Not at hne
  have hs (k : Copies J) : |∑ y : Residue J, W y * g.test F (read J y + offset J k)| <
      exp (-(b^172)) * Fintype.card (Residue J) := by
    have ht := hne m F (shiftOrbit g (offset J k)) hF
    rw [av,avg,card_univ,abs_div,Nat.abs_cast,div_lt_iff₀ hR] at ht
    exact ht
  have hlt := sum_lt_sum_of_nonempty (univ_nonempty (α := Copies J)) (fun k _ => hs k)
  rw [sum_const,card_univ,nsmul_eq_mul] at hlt
  have hle := abs_sum_le_sum_abs
    (fun k : Copies J => ∑ y : Residue J, W y * g.test F (read J y + offset J k)) univ
  rw [hcard] at hr
  linarith only [hr,hlt,hle]

end DX
end FourTerm
