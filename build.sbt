ThisBuild / scalaVersion := "3.3.3"
ThisBuild / version      := "0.1.0"

lazy val root = (project in file("."))
  .settings(
    name := "sat-consistency",
    libraryDependencies ++= Seq(
      "de.uni-freiburg.informatik.ultimate" % "smtinterpol" % "2.5-1388-ga5a4ab0c",
      "org.scalameta" %% "munit" % "1.0.0" % Test
    )
  )
