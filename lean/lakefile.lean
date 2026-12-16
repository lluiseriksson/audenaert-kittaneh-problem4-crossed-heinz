import Lake
open Lake DSL

package «crossed_heinz» where
  moreLeanArgs := #["-DwarningAsError=true"]

@[default_target]
lean_lib «CrossedHeinz» where
  roots := #[`CrossedHeinz]