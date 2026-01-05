(******************************************************************************)
(*                                                                            *)
(*            Underwriting: Insurance Risk Classification Rules               *)
(*                                                                            *)
(*     Formal verification of insurance underwriting decision logic.          *)
(*     Encodes risk factor weighting, class rating, exclusion triggers,       *)
(*     and adverse selection constraints.                                     *)
(*                                                                            *)
(*     "The business of insurance is the business of doubt."                  *)
(*     - Benjamin Graham, 1949                                                *)
(*                                                                            *)
(*     Author: Charles C. Norton                                              *)
(*     Date: January 5, 2026                                                  *)
(*     License: MIT                                                           *)
(*                                                                            *)
(******************************************************************************)

Require Import Coq.Arith.Arith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Import ListNotations.

